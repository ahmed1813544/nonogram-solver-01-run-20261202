# Nonogram Solver

[![bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ahmed1813544/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ahmed1813544/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver written for the
[make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).
It answers a set of 10 puzzles in one run, well inside the 60-second wall
budget, using only the Node 22 standard library — no dependencies.

## How it works

- **Exact line solving.** Each row and column is solved by a prefix/suffix
  dynamic program over its block clues: a cell is forced when every
  placement consistent with the cells already known agrees on it. Lines are
  re-solved from a queue whenever one of their cells changes, until the
  line-solving fixed point is reached.
- **Full probing.** Before branching, every still-unknown cell is tried both
  ways with propagation; a value that contradicts forces the other one.
  Probing to a fixpoint at the root collapses most puzzles to a small core.
- **Search.** When propagation and probing stall, the solver branches on the
  undecided line with the fewest consistent placements, trying each
  placement in a deterministic order, with trail-based undo on backtrack.
  Every finished grid is verified against all row and column clues before
  it is written out.
- **Deterministic, counted budgets.** All work budgets are counted (line
  solves, search nodes), never wall-clock time, so two runs on the same set
  produce byte-identical output.

## Usage

```
node main.ts
```

It reads puzzles from `$MAKEFUN_INPUT_DIR` (default `/input`) — each
`<id>/puzzle.txt` holds `width height`, then one line of space-separated
block lengths per row, then one per column — and writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` for each, one line per row of `#`
(filled) and `.` (empty).

## Practice result

On the kit's practice set it solves 6 of 10 puzzles (the two 15–25, the two
20–30, and the two 40–50 ones) in about 2 seconds total; the four 60–70
puzzles are the hard ones and remain unsolved within the counted budgets.
