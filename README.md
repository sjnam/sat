# A SAT package for Go

*The Korean version of this file is [README.ko.md](README.ko.md).*

A Go port of
[**SAT13**](https://www-cs-faculty.stanford.edu/~knuth/programs/sat13.w)
(Algorithm 7.2.2.2C, CDCL), the fastest of the SAT solvers Knuth wrote while
preparing §7.2.2.2 of *The Art of Computer Programming*. Knuth's program is a
command that reads clauses from standard input; this package turns the same
machinery into a library, so that another Go program can hand it clauses and
get an answer back. The porting rule was a single one: **on the same input
with the same parameters, the mem counts must come out exactly as they do in
the C original.**

```sh
go get github.com/sjnam/sat
```

## A taste

```go
s := sat.New()
x, y := s.NewVar(), s.Lookup("y") // an anonymous variable and a named one
s.AddClause(x, y.Not())
s.AddClause(y)

st, err := s.Solve(context.Background()) // sat.Sat, sat.Unsat, sat.Unknown
if st == sat.Sat {
    fmt.Println(s.Value(x), s.Model()) // one literal's value; the solution in trail order
}
fmt.Println(s.Stats()) // shaped like Knuth's parting message
```

Add more clauses and solve again, and nothing is built from scratch: the
learned clauses, the activity scores, the old values, and the literals that
became true at level 0 all carry over. Given assumption literals, the solver
works under those assumptions.

```go
st, err = s.Solve(ctx, x, y)  // solve assuming x and y
if st == sat.Unsat {
    fmt.Println(s.Failed())   // the guilty assumptions; empty means UNSAT regardless of them
}
s.AddClause(x.Not(), y.Not()) // add another clause
st, err = s.Solve(ctx)        // and solve again, keeping what was learned
```

What else it can do:

- **Preprocessing** — `Simplify` is Knuth's SAT12. The values of the variables
  it eliminates come back out of the erp data, so `Value` and `Model` still
  answer in terms of the original variables. `WriteSimplified` and `WriteERP`
  write exactly what the original sat12 writes.
- **Certificates** — write the learned clauses to `SetProof`, and on UNSAT
  they are a certificate of unsatisfiability (Theorem G of §7.2.2.2).
  `Params.LearnSave` is the original's `K` option.
- **The trail** — `SetTrace` hands over the trail just before each decision the
  solver makes, that is, at step C5. It is the partial assignment propagation
  has finished with.
- **Reading** — `ReadDIMACS` and `ReadKnuth` read clauses from a file.
- **Parameters** — `Params` holds Knuth's command-line options. Give them by
  the option letters, as in `Params.Set("s3")`, or set the fields directly.
  Changing anything but `Timeout` and `Doomsday` throws the kept state away.
  Reaching the mem limit returns `ErrTimeout`; a cancelled `context` returns
  `Unknown` together with `ctx.Err()`.

Literals follow Knuth: for variable k they are `2k` (positive) and `2k+1`
(negative). Variables are numbered in the order their names first appear, and
the name of DIMACS variable k is `"k"`.

## Checked against the original

All 113 of Knuth's benchmarks were run against the C original with a cutoff at
10⁸ mems, and neither the setup mems nor the solving mems are off by one. The
SAT12 preprocessing agrees on all 113 as well — the mems, the reduced clauses,
and the erp file — and the problems in `testdata` go through the whole original
pipeline (`sat12 | sat13 | sat12-erp`) and are compared at every step.

Assumption literals and incremental solving are not in the original, so there
are no mem counts to compare. What is checked instead is that the answers are
right: against a routine that enumerates every assignment, and against the
answer of a freshly built solver after each benchmark is split into four parts
and solved cumulatively. A first solve with no assumptions still matches the
original mem for mem.

## Examples

```sh
go run ./examples/waerden -j 3 -k 3     # the van der Waerden number W(3,3) = 9
go run ./examples/queens -n 8 -count    # count the 92 solutions to 8 queens
go run ./examples/sudoku                # Inkala's sudoku, and a proof its solution is unique
go run ./examples/life                  # running the Game of Life backwards
go run ./examples/factor -n 4294967297  # a multiplier run backwards: F5 = 641 × 6700417
go run ./examples/hamsat -m 6 -n 6      # a closed knight's tour, found by adding cutset clauses
```

All six are literate programs. `queens` and `sudoku` add a clause blocking each
solution they find, and `hamsat` adds cutset clauses, so all three solve
incrementally. `hamsat` is a port of HAMSAT (Algorithm 7.2.2.4C), which Knuth
wrote in April 2026; on twenty-four SGB graph files its answers all agreed with
the original's.

## Building

To work on the `.gw` webs you need [GWEB](https://github.com/sjnam/gweb). The
library's `.go` files are in the repository, so anyone who merely imports the
package does not.

```sh
make        # tangle the .gw webs into Go and build
make test   # run the tests
make pdf    # typeset the literate documents
make check  # insist that the typesetting logs hold no warning at all
```

To test against the whole of Knuth's benchmark suite, unpack
[SATexamples.tgz](https://www-cs-faculty.stanford.edu/~knuth/programs/SATexamples.tgz)
and run something like `SATEXAMPLES=<that directory> go test ./...`.

## Files

- `sat.gw` (literals and the face of the solver), `io.gw` (Knuth's format and
  DIMACS), `cdcl.gw` (the heart of SAT13, with assumptions and incremental
  solving), `simplify.gw` (SAT12 preprocessing and restoration) — the four webs
  this package is made of
- `knuth/` — Knuth's original CWEB programs
- `testdata/` — six small problems picked from SATexamples, each in both formats
- `taocp-7.2.2.2-exercises/` — careful readings, made with this package, of the
  §7.2.2.2 exercises that Knuth's news page asks readers to verify. There is an
  English report and a literate program for each, and since the solver's answers
  are checked against routes that avoid SAT wherever one exists, the readings
  double as tests of the package.
