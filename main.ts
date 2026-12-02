// Nonogram solver: complete per-line propagation plus deterministic search.
//
// Method (original work, written for this entry):
//  - Each row/column is solved exactly by a prefix/suffix dynamic program
//    over its block clues: a cell is forced when every placement consistent
//    with the cells already known agrees on it. Repeating this over rows and
//    columns, driven by a queue of lines whose cells changed, reaches the
//    line-solving fixed point.
//  - When propagation stalls with cells still unknown, the solver branches:
//    it picks the line with the fewest unknown cells, takes its first unknown
//    cell, and tries filled/empty in the order the placement counts of that
//    line favour (more consistent placements first). Assignments are recorded
//    on a trail and undone on backtrack, so no grid is ever copied.
//  - Every finished grid is verified against all row and column clues
//    before it is written out.
//  - All budgets are counted work (line solves, search nodes), never wall
//    time, so two runs on the same set produce identical output.
//
// Usage: node main.ts, reading puzzles from $MAKEFUN_INPUT_DIR (default
// /input) and writing solutions to $MAKEFUN_OUTPUT_DIR (default /output).
// Each instance <id>/puzzle.txt holds "width height", then one line of
// space-separated block lengths per row, then one per column. Each answer is
// <id>/solution.txt: one line per row, '#' filled, '.' empty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Counted-work budgets. A line solve is one unit of work; a search node is
// one unit too. These keep the whole 10-puzzle set far inside the 60 s wall
// on a single CPU while leaving room for a harder final set.
const NODE_CAP_PER_PUZZLE = 60000;
const WORK_CAP_PER_PUZZLE = 150000;
const WORK_CAP_TOTAL = 400000;
const COUNT_CAP = 1000000000;
// Branch over a line's placements when it has at most this many.
const PLACE_CAP = 256;
// Line solves a single search node may spend on one probing pass before
// branching anyway (a partial pass is still sound: every forcing it made is
// real, it just did not try every cell).
const PROBE_WORK_PER_NODE = 30000;

interface Puzzle {
  id: string;
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parseClue(line: string | undefined): number[] {
  const t = (line ?? '').trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map((s) => Number(s));
}

function parsePuzzle(id: string, text: string): Puzzle {
  const raw = text.split('\n');
  while (raw.length > 0 && raw[raw.length - 1]!.trim() === '') raw.pop();
  const [w, h] = raw[0]!.trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(parseClue(raw[1 + r]));
  for (let c = 0; c < w; c++) cols.push(parseClue(raw[1 + h + c]));
  return { id, w, h, rows, cols };
}

function blocksOf(line: string): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === '#') run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameBlocks(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

class Solver {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array;
  trail: number[] = [];
  queue: number[] = [];
  queueHead = 0;
  inQueue: Uint8Array;
  work = 0;
  nodes = 0;
  aborted = false;
  nodeCap: number;
  workCap: number;
  sharedWork: { total: number };
  // Scratch buffers, sized once per puzzle.
  cell: Int8Array;
  emptyPref: Int32Array;
  pref: Uint8Array;
  suff: Uint8Array;
  countPref: Float64Array;
  countSuff: Float64Array;
  canFillDiff: Int32Array;
  maxK: number;
  // Fixed slack of each line's clue: free cells beyond the blocks and their
  // mandatory separators. Small slack means few placements.
  lineSlack: Int32Array;

  constructor(p: Puzzle, nodeCap: number, workCap: number, sharedWork: { total: number }) {
    this.w = p.w;
    this.h = p.h;
    this.rows = p.rows;
    this.cols = p.cols;
    this.grid = new Int8Array(p.w * p.h);
    this.inQueue = new Uint8Array(p.h + p.w);
    this.nodeCap = nodeCap;
    this.workCap = workCap;
    this.sharedWork = sharedWork;
    let maxK = 0;
    let maxN = 0;
    for (const r of p.rows) {
      if (r.length > maxK) maxK = r.length;
      if (p.w > maxN) maxN = p.w;
    }
    for (const c of p.cols) {
      if (c.length > maxK) maxK = c.length;
      if (p.h > maxN) maxN = p.h;
    }
    this.maxK = maxK;
    this.cell = new Int8Array(maxN);
    this.emptyPref = new Int32Array(maxN + 1);
    const size = (maxN + 1) * (maxK + 1);
    this.pref = new Uint8Array(size);
    this.suff = new Uint8Array(size);
    this.countPref = new Float64Array(size);
    this.countSuff = new Float64Array(size);
    this.canFillDiff = new Int32Array(maxN + 1);
    this.lineSlack = new Int32Array(p.h + p.w);
    for (let l = 0; l < p.h + p.w; l++) {
      const blocks = l < p.h ? p.rows[l]! : p.cols[l - p.h]!;
      let used = blocks.length > 0 ? blocks.length - 1 : 0;
      for (const b of blocks) used += b;
      this.lineSlack[l] = (l < p.h ? p.w : p.h) - used;
    }
  }

  lineLength(line: number): number {
    return line < this.h ? this.w : this.h;
  }

  lineBlocks(line: number): number[] {
    return line < this.h ? this.rows[line]! : this.cols[line - this.h]!;
  }

  enqueue(line: number): void {
    if (!this.inQueue[line]) {
      this.inQueue[line] = 1;
      this.queue.push(line);
    }
  }

  // Record an assignment. Returns false on an immediate contradiction.
  assign(idx: number, value: number): boolean {
    const cur = this.grid[idx]!;
    if (cur !== UNKNOWN) return cur === value;
    this.grid[idx] = value;
    this.trail.push(idx);
    const r = Math.floor(idx / this.w);
    const c = idx - r * this.w;
    this.enqueue(r);
    this.enqueue(this.h + c);
    return true;
  }

  undoTo(mark: number): void {
    for (let i = this.trail.length - 1; i >= mark; i--) {
      this.grid[this.trail[i]!] = UNKNOWN;
    }
    this.trail.length = mark;
    // Drop any queued lines: the grid is exactly as it was at the mark, a
    // fixed point, so no line needs re-solving until a new value is tried.
    this.queue.length = 0;
    this.queueHead = 0;
    this.inQueue.fill(0);
  }

  // Fill this.cell with the line's current cells. Returns the line length.
  gather(line: number): number {
    const n = this.lineLength(line);
    if (line < this.h) {
      const base = line * this.w;
      for (let i = 0; i < n; i++) this.cell[i] = this.grid[base + i]!;
    } else {
      const c = line - this.h;
      for (let i = 0; i < n; i++) this.cell[i] = this.grid[i * this.w + c]!;
    }
    return n;
  }

  // Solve one line exactly. Returns -1 on contradiction, 0 for no change,
  // 1 when it assigned at least one cell.
  lineSolve(line: number): number {
    const n = this.gather(line);
    const blocks = this.lineBlocks(line);
    const k = blocks.length;
    const stride = this.maxK + 1;
    const cell = this.cell;
    const pref = this.pref;
    const suff = this.suff;
    const ep = this.emptyPref;

    // Prefix counts of forced-empty cells, for O(1) "block fits here" tests
    // (inlined below as ep[s + len] - ep[s] === 0).
    ep[0] = 0;
    for (let i = 0; i < n; i++) {
      ep[i + 1] = ep[i]! + (cell[i] === EMPTY ? 1 : 0);
    }

    // pref[i][j]: first j blocks fit inside cells [0, i).
    // Fill the whole (n+1) x stride region: indices run to n*stride + k.
    pref.fill(0, 0, (n + 1) * stride);
    pref[0] = 1;
    for (let i = 1; i <= n; i++) {
      pref[i * stride] = cell[i - 1] !== FILLED && pref[(i - 1) * stride] === 1 ? 1 : 0;
    }
    for (let i = 1; i <= n; i++) {
      const cellFilled = cell[i - 1] === FILLED;
      const base = i * stride;
      const prevBase = (i - 1) * stride;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (!cellFilled && pref[prevBase + j] === 1) {
          v = 1;
        } else {
          const len = blocks[j - 1]!;
          if (i >= len && ep[i]! - ep[i - len]! === 0) {
            if (i - len === 0) {
              if (pref[j - 1] === 1) v = 1;
            } else if (
              cell[i - len - 1] !== FILLED &&
              pref[(i - len - 1) * stride + (j - 1)] === 1
            ) {
              v = 1;
            }
          }
        }
        pref[base + j] = v;
      }
    }
    if (pref[n * stride + k] !== 1) return -1;

    // suff[i][j]: blocks j..k-1 fit inside cells [i, n).
    suff.fill(0, 0, (n + 1) * stride);
    suff[n * stride + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const cellFilled = cell[i] === FILLED;
      const base = i * stride;
      const nextBase = (i + 1) * stride;
      suff[base + k] = !cellFilled && suff[nextBase + k] === 1 ? 1 : 0;
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (!cellFilled && suff[nextBase + j] === 1) {
          v = 1;
        } else {
          const len = blocks[j]!;
          if (i + len <= n && ep[i + len]! - ep[i]! === 0) {
            if (i + len === n) {
              if (j + 1 === k) v = 1;
            } else if (
              cell[i + len] !== FILLED &&
              suff[(i + len + 1) * stride + (j + 1)] === 1
            ) {
              v = 1;
            }
          }
        }
        suff[base + j] = v;
      }
    }

    // Cells that can be filled: mark every cell covered by some consistent
    // placement of some block, via a difference array. Placing block j at s
    // needs the first j blocks inside [0, s-1] with cell s-1 empty (the
    // mandatory separator after them): pref[s][j] alone would let the
    // previous block end flush at s-1, adjacent to this one, and pref[s-1][j]
    // alone would not check the separator cell itself.
    const diff = this.canFillDiff;
    diff.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const len = blocks[j]!;
      for (let s = 0; s + len <= n; s++) {
        if (s === 0 ? j !== 0 : cell[s - 1] === FILLED || pref[(s - 1) * stride + j] !== 1) continue;
        if (ep[s + len]! - ep[s]! !== 0) continue;
        let after = 0;
        if (s + len === n) {
          after = j + 1 === k ? 1 : 0;
        } else if (
          cell[s + len] !== FILLED &&
          suff[(s + len + 1) * stride + (j + 1)] === 1
        ) {
          after = 1;
        }
        if (after === 1) {
          diff[s] = diff[s]! + 1;
          diff[s + len] = diff[s + len]! - 1;
        }
      }
    }

    let changed = 0;
    let running = 0;
    for (let p = 0; p < n; p++) {
      running += diff[p]!;
      const canFill = running > 0;
      let canEmpty = false;
      for (let j = 0; j <= k; j++) {
        if (pref[p * stride + j] === 1 && suff[(p + 1) * stride + j] === 1) {
          canEmpty = true;
          break;
        }
      }
      const cur = cell[p]!;
      if (cur === FILLED) {
        if (!canFill) return -1;
      } else if (cur === EMPTY) {
        if (!canEmpty) return -1;
      } else {
        if (!canFill && !canEmpty) return -1;
        if (canFill && !canEmpty) {
          const idx = line < this.h ? line * this.w + p : p * this.w + (line - this.h);
          if (!this.assign(idx, FILLED)) return -1;
          changed = 1;
        } else if (canEmpty && !canFill) {
          const idx = line < this.h ? line * this.w + p : p * this.w + (line - this.h);
          if (!this.assign(idx, EMPTY)) return -1;
          changed = 1;
        }
      }
    }
    return changed;
  }

  propagate(): boolean {
    while (this.queueHead < this.queue.length) {
      const line = this.queue[this.queueHead++]!;
      this.inQueue[line] = 0;
      this.work++;
      this.sharedWork.total++;
      if (this.lineSolve(line) < 0) {
        this.queue.length = 0;
        this.queueHead = 0;
        this.inQueue.fill(0);
        return false;
      }
    }
    return true;
  }

  // Counting DP for one line: fill countPref/countSuff (capped) and return
  // the number of placements consistent with the known cells, capped at
  // PLACE_CAP + 1 (so "more than PLACE_CAP" is one value).
  countLine(line: number): number {
    this.work++;
    this.sharedWork.total++;
    const n = this.gather(line);
    const blocks = this.lineBlocks(line);
    const k = blocks.length;
    const stride = this.maxK + 1;
    const cell = this.cell;
    const cp = this.countPref;
    const cs = this.countSuff;
    const ep = this.emptyPref;
    ep[0] = 0;
    for (let i = 0; i < n; i++) {
      ep[i + 1] = ep[i]! + (cell[i] === EMPTY ? 1 : 0);
    }

    cp.fill(0, 0, (n + 1) * stride);
    cp[0] = 1;
    for (let i = 1; i <= n; i++) {
      cp[i * stride] = cell[i - 1] !== FILLED ? cp[(i - 1) * stride]! : 0;
    }
    for (let i = 1; i <= n; i++) {
      const cellFilled = cell[i - 1] === FILLED;
      const base = i * stride;
      const prevBase = (i - 1) * stride;
      for (let j = 1; j <= k; j++) {
        let v = cellFilled ? 0 : cp[prevBase + j]!;
        const len = blocks[j - 1]!;
        if (i >= len && ep[i]! - ep[i - len]! === 0) {
          if (i - len === 0) v += cp[j - 1]!;
          else if (cell[i - len - 1] !== FILLED) v += cp[(i - len - 1) * stride + (j - 1)]!;
        }
        cp[base + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
    cs.fill(0, 0, (n + 1) * stride);
    cs[n * stride + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const cellFilled = cell[i] === FILLED;
      const base = i * stride;
      const nextBase = (i + 1) * stride;
      cs[base + k] = cellFilled ? 0 : cs[nextBase + k]!;
      for (let j = k - 1; j >= 0; j--) {
        let v = cellFilled ? 0 : cs[nextBase + j]!;
        const len = blocks[j]!;
        if (i + len <= n && ep[i + len]! - ep[i]! === 0) {
          if (i + len === n) {
            if (j + 1 === k) v += 1;
          } else if (cell[i + len] !== FILLED) {
            v += cs[(i + len + 1) * stride + (j + 1)]!;
          }
        }
        cs[base + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
    const total = cp[n * stride + k]!;
    return total > PLACE_CAP ? PLACE_CAP + 1 : total;
  }

  // Enumerate every placement of a line consistent with its known cells.
  // Returns null when there are more than cap placements. Each placement is
  // a full FILLED/EMPTY pattern for the line, in deterministic order.
  enumeratePlacements(line: number, cap: number): Int8Array[] | null {
    const n = this.gather(line);
    const blocks = this.lineBlocks(line);
    const k = blocks.length;
    const cell = this.cell;
    const minLen = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) {
      minLen[j] = minLen[j + 1]! + blocks[j]! + (j + 1 < k ? 1 : 0);
    }
    const placements: Int8Array[] = [];
    // Record block starts and build each placement from them at the leaf:
    // sharing one scratch pattern across the recursion would leave the
    // separator cell after each block holding a stale value from an earlier
    // branch, corrupting the placement and losing the true one.
    const starts: number[] = [];
    const rec = (j: number, start: number): boolean => {
      if (placements.length >= cap) return false;
      if (j === k) {
        for (let i = start; i < n; i++) if (cell[i] === FILLED) return true;
        const pat = new Int8Array(n);
        pat.fill(EMPTY);
        for (let t = 0; t < starts.length; t++) {
          for (let i = starts[t]!; i < starts[t]! + blocks[t]!; i++) pat[i] = FILLED;
        }
        placements.push(pat);
        return true;
      }
      const len = blocks[j]!;
      for (let s = start; s + minLen[j]! <= n; s++) {
        let ok = true;
        for (let i = start; i < s; i++) {
          if (cell[i] === FILLED) {
            ok = false;
            break;
          }
        }
        // A forced filled cell in the gap rules out this and every later
        // start, since the gap only grows.
        if (!ok) break;
        for (let i = s; i < s + len; i++) {
          if (cell[i] === EMPTY) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        if (s + len < n && cell[s + len] === FILLED) continue;
        starts.push(s);
        if (!rec(j + 1, s + len + 1)) return false;
        starts.pop();
      }
      return true;
    };
    rec(0, 0);
    if (placements.length >= cap) return null;
    return placements;
  }

  // Order placements so the most "central" one is tried first: score each
  // by how many of its cells agree with the majority value across all
  // placements. Ties keep generation order (the sort is stable).
  orderPlacements(placements: Int8Array[], n: number): Int8Array[] {
    const fillCount = new Int32Array(n);
    for (const pl of placements) {
      for (let i = 0; i < n; i++) if (pl[i] === FILLED) fillCount[i] = fillCount[i]! + 1;
    }
    const scored = placements.map((pl) => {
      let score = 0;
      for (let i = 0; i < n; i++) {
        const majorityFilled = fillCount[i]! * 2 > placements.length;
        if ((pl[i] === FILLED) === majorityFilled) score++;
      }
      return { pl, score };
    });
    scored.sort((a, b) => b.score - a.score);
    return scored.map((s) => s.pl);
  }

  // Placement counts for one line, capped: how many consistent placements
  // leave cell p filled vs empty. Used only to order the two branch values.
  branchOrder(line: number, p: number): number[] {
    const n = this.lineLength(line);
    const blocks = this.lineBlocks(line);
    const k = blocks.length;
    const stride = this.maxK + 1;
    const cell = this.cell;
    // countLine re-gathers the line and fills countPref/countSuff.
    this.countLine(line);
    const cp = this.countPref;
    const cs = this.countSuff;
    const ep = this.emptyPref;
    ep[0] = 0;
    for (let i = 0; i < n; i++) {
      ep[i + 1] = ep[i]! + (cell[i] === EMPTY ? 1 : 0);
    }

    let waysEmpty = 0;
    for (let j = 0; j <= k; j++) {
      waysEmpty += cp[p * stride + j]! * cs[(p + 1) * stride + j]!;
      if (waysEmpty > COUNT_CAP) waysEmpty = COUNT_CAP;
    }
    let waysFill = 0;
    for (let j = 0; j < k; j++) {
      const len = blocks[j]!;
      for (let s = 0; s + len <= n; s++) {
        if (s > p || p >= s + len) continue;
        if (ep[s + len]! - ep[s]! !== 0) continue;
        // First j blocks must end by s-1 with cell s-1 empty (separator).
        if (s === 0 ? j !== 0 : cell[s - 1] === FILLED || cp[(s - 1) * stride + j] === 0) continue;
        let after = 0;
        if (s + len === n) after = j + 1 === k ? 1 : 0;
        else if (cell[s + len] !== FILLED) after = cs[(s + len + 1) * stride + (j + 1)]!;
        waysFill += (s === 0 ? 1 : cp[(s - 1) * stride + j]!) * after;
        if (waysFill > COUNT_CAP) waysFill = COUNT_CAP;
      }
    }
    return waysFill >= waysEmpty ? [FILLED, EMPTY] : [EMPTY, FILLED];
  }

  // Count the unknown cells of a line and find its first unknown cell.
  lineUnknowns(line: number): { unknown: number; first: number } {
    const n = this.lineLength(line);
    let unknown = 0;
    let first = -1;
    if (line < this.h) {
      const base = line * this.w;
      for (let i = 0; i < n; i++) {
        if (this.grid[base + i] === UNKNOWN) {
          unknown++;
          if (first < 0) first = base + i;
        }
      }
    } else {
      const c = line - this.h;
      for (let i = 0; i < n; i++) {
        if (this.grid[i * this.w + c] === UNKNOWN) {
          unknown++;
          if (first < 0) first = i * this.w + c;
        }
      }
    }
    return { unknown, first };
  }

  // Pick the line to branch or probe on. Counting placements for every line
  // at every node would dominate the run, so only a few candidates are
  // counted: the lines with the fewest unknown cells and the lines with the
  // smallest clue slack. Returns null when the grid is complete.
  pickBranchLine(): {
    line: number;
    count: number;
    fewestLine: number;
    fewestFirst: number;
  } | null {
    const total = this.h + this.w;
    const unknowns = new Int32Array(total);
    const firsts = new Int32Array(total);
    let fewestLine = -1;
    let fewestUnknown = Infinity;
    let fewestFirst = -1;
    for (let line = 0; line < total; line++) {
      const u = this.lineUnknowns(line);
      unknowns[line] = u.unknown;
      firsts[line] = u.first;
      if (u.unknown > 0 && u.unknown < fewestUnknown) {
        fewestUnknown = u.unknown;
        fewestLine = line;
        fewestFirst = u.first;
      }
    }
    if (fewestLine < 0) return null;
    // Candidate lines: fewest unknowns first, then smallest slack.
    const candidates: number[] = [];
    const seen = new Uint8Array(total);
    for (let t = 0; t < 6; t++) {
      let best = -1;
      let bestU = Infinity;
      for (let line = 0; line < total; line++) {
        if (unknowns[line] === 0 || seen[line]) continue;
        if (unknowns[line] < bestU) {
          bestU = unknowns[line];
          best = line;
        }
      }
      if (best < 0) break;
      seen[best] = 1;
      candidates.push(best);
    }
    for (let t = 0; t < 4; t++) {
      let best = -1;
      let bestS = Infinity;
      for (let line = 0; line < total; line++) {
        if (unknowns[line] === 0 || seen[line]) continue;
        if (this.lineSlack[line]! < bestS) {
          bestS = this.lineSlack[line]!;
          best = line;
        }
      }
      if (best < 0) break;
      seen[best] = 1;
      candidates.push(best);
    }
    let bestLine = -1;
    let bestCount = Infinity;
    for (const line of candidates) {
      const cnt = this.countLine(line);
      if (cnt > 1 && cnt < bestCount) {
        bestCount = cnt;
        bestLine = line;
        if (cnt === 2) break;
      }
    }
    return { line: bestLine, count: bestCount, fewestLine, fewestFirst };
  }

  // Full probing pass: for every unknown cell, try each value in turn,
  // propagate, and if a value contradicts, the opposite value is forced.
  // Returns the number of cells forced, or -1 when a forced value itself
  // contradicts (so the node is dead). A pass is bounded by
  // PROBE_WORK_PER_NODE; stopping early is sound, it just leaves some cells
  // unprobed. Deterministic: cells are scanned in row-major order, starting
  // from a rotating offset (so a capped pass does not always probe only the
  // top of the grid — over successive passes the whole grid gets covered).
  probePasses = 0;
  fullProbePass(): number {
    const entryWork = this.work;
    let forced = 0;
    const total = this.grid.length;
    this.probePasses++;
    const start = (this.probePasses * 7919) % total;
    for (let t = 0; t < total; t++) {
      const idx = (start + t) % total;
      if (this.grid[idx] !== UNKNOWN) continue;
      for (const value of [FILLED, EMPTY]) {
        const mark = this.trail.length;
        this.assign(idx, value);
        const ok = this.propagate();
        this.undoTo(mark);
        if (!ok) {
          this.assign(idx, value === FILLED ? EMPTY : FILLED);
          if (!this.propagate()) return -1;
          forced++;
          break;
        }
        if (this.work - entryWork > PROBE_WORK_PER_NODE) return forced;
      }
      if (this.work - entryWork > PROBE_WORK_PER_NODE) break;
    }
    return forced;
  }

  // Repeat full probing passes until a pass forces nothing. Returns false
  // on contradiction. Stops early when a pass forces almost nothing: on
  // large puzzles probing can be unproductive, and the passes then only
  // burn work that the search needs. Also stops at the counted work caps,
  // so the root phase alone can never eat the whole set's budget.
  fullProbeFixpoint(): boolean {
    for (;;) {
      const forced = this.fullProbePass();
      if (forced < 0) return false;
      if (forced < 6) return true;
      if (this.work > this.workCap || this.sharedWork.total > WORK_CAP_TOTAL) return true;
    }
  }

  // Pick the branching move. Prefer the undecided line with the fewest
  // consistent placements (a whole-line branch constrains far more than a
  // single cell); if every candidate line has too many placements, fall back
  // to a single-cell branch on the line with the fewest unknown cells.
  // Returns null when the grid is complete.
  chooseBranch():
    | { kind: 'placements'; line: number; placements: Int8Array[] }
    | { kind: 'cell'; idx: number; order: number[] }
    | null {
    const pick = this.pickBranchLine();
    if (pick === null) return null;
    if (pick.line >= 0 && pick.count <= PLACE_CAP) {
      const placements = this.enumeratePlacements(pick.line, PLACE_CAP + 1);
      if (placements !== null && placements.length > 1) {
        return {
          kind: 'placements',
          line: pick.line,
          placements: this.orderPlacements(placements, this.lineLength(pick.line)),
        };
      }
    }
    const fewestLine = pick.fewestLine;
    const p =
      fewestLine < this.h
        ? pick.fewestFirst - fewestLine * this.w
        : Math.floor(pick.fewestFirst / this.w);
    return { kind: 'cell', idx: pick.fewestFirst, order: this.branchOrder(fewestLine, p) };
  }

  verify(): boolean {
    for (let r = 0; r < this.h; r++) {
      let line = '';
      for (let c = 0; c < this.w; c++) line += this.grid[r * this.w + c] === FILLED ? '#' : '.';
      if (!sameBlocks(blocksOf(line), this.rows[r]!)) return false;
    }
    for (let c = 0; c < this.w; c++) {
      let line = '';
      for (let r = 0; r < this.h; r++) line += this.grid[r * this.w + c] === FILLED ? '#' : '.';
      if (!sameBlocks(blocksOf(line), this.cols[c]!)) return false;
    }
    return true;
  }

  dfs(): boolean {
    this.nodes++;
    if (
      this.nodes > this.nodeCap ||
      this.work > this.workCap ||
      this.sharedWork.total > WORK_CAP_TOTAL
    ) {
      this.aborted = true;
      return false;
    }
    if (!this.propagate()) return false;
    // One full probing pass per node: cheap for nearly-solved nodes, and it
    // keeps wrong branches short by forcing what the branch implies.
    if (this.fullProbePass() < 0) return false;
    const branch = this.chooseBranch();
    if (branch === null) return this.verify();
    const mark = this.trail.length;
    if (branch.kind === 'placements') {
      const line = branch.line;
      const n = this.lineLength(line);
      for (const pl of branch.placements) {
        let ok = true;
        for (let i = 0; i < n; i++) {
          const idx =
            line < this.h ? line * this.w + i : i * this.w + (line - this.h);
          if (this.grid[idx] === UNKNOWN) {
            if (!this.assign(idx, pl[i]!)) {
              ok = false;
              break;
            }
          }
        }
        if (ok && this.dfs()) return true;
        this.undoTo(mark);
        if (this.aborted) return false;
      }
      return false;
    }
    for (const value of branch.order) {
      this.assign(branch.idx, value);
      if (this.dfs()) return true;
      this.undoTo(mark);
      if (this.aborted) return false;
    }
    return false;
  }

  // Solve; on success the grid holds a verified solution. On failure (budget
  // exhausted) the grid holds the best partial state found, with unknowns
  // left for the caller to render as empty.
  solve(): boolean {
    for (let l = 0; l < this.h + this.w; l++) this.enqueue(l);
    if (!this.propagate()) return false;
    // Probe to a fixpoint at the root: this alone collapses most random
    // puzzles to a small core before any branching starts.
    if (!this.fullProbeFixpoint()) return false;
    return this.dfs();
  }

  render(): string {
    const lines: string[] = [];
    for (let r = 0; r < this.h; r++) {
      let line = '';
      for (let c = 0; c < this.w; c++) {
        line += this.grid[r * this.w + c] === FILLED ? '#' : '.';
      }
      lines.push(line);
    }
    return lines.join('\n') + '\n';
  }
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const puzzles: Puzzle[] = [];
  for (const id of ids) {
    puzzles.push(parsePuzzle(id, readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8')));
  }
  // Smallest first: cheap wins banked early, and the remaining work budget
  // is spent where it matters, on the big puzzles.
  puzzles.sort((a, b) => a.w * a.h - b.w * b.h || (a.id < b.id ? -1 : 1));
  const sharedWork = { total: 0 };
  for (const p of puzzles) {
    const solver = new Solver(p, NODE_CAP_PER_PUZZLE, WORK_CAP_PER_PUZZLE, sharedWork);
    solver.solve();
    mkdirSync(join(outputDir, p.id), { recursive: true });
    writeFileSync(join(outputDir, p.id, 'solution.txt'), solver.render());
  }
}

main();
