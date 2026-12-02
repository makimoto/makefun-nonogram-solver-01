# Nonogram solver

Solves nonograms using line propagation, probing, and bounded depth-first search.

Run with Node.js 22 from this directory.

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

The directories default to `/input` and `/output`. Each puzzle lives at `<id>/puzzle.txt`. The solver writes `<id>/solution.txt` and renders unresolved cells as dots.

Licensed under the MIT License. See [LICENSE](LICENSE).
