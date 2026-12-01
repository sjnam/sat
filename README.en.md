# A SAT package for Go

*The Korean original of this file is [README.md](README.md).*

A Go port of
[**SAT13**](https://www-cs-faculty.stanford.edu/~knuth/programs/sat13.w)
(Algorithm 7.2.2.2C, CDCL), the fastest of the SAT solvers Knuth wrote while
preparing §7.2.2.2 of *The Art of Computer Programming*.

Knuth's program is a command that reads clauses from standard input. This
package turns the same machinery into a library, so that another Go program can
hand it clauses and get an answer back. The porting rule was a single one:
**on the same input with the same parameters, the mem counts must come out
exactly as they do in the C original.**

## Progress

| Stage | Web | What is in it | Status |
| --- | --- | --- | --- |
| 1 | `sat.gw` | literals, the face of the solver, stacking clauses | done |
| 1 | `io.gw` | reading Knuth's format and DIMACS format | done |
| 2 | `cdcl.gw` | the heart of SAT13: forcing, activity, clause learning, clause recycling | done |
| 3 | `simplify.gw` | SAT12 preprocessing and SAT12-ERP restoration | done |
| 4 | `cdcl.gw` | assumption literals, incremental solving that keeps its state between solves | done |

All 113 of Knuth's benchmarks were run against the C original with a cutoff at
10⁸ mems, and neither the setup mems nor the solving mems are off by one. The
six small problems in `testdata` are solved all the way through, under varying
parameters, and compared.

The SAT12 preprocessing agrees with the C original on all 113 benchmarks too:
the mems, the reduced clauses, and the erp file are all the same. Eight
problems in `testdata` go through the whole original pipeline
(`sat12 | sat13 | sat12-erp`) under eight sets of parameters — preprocessed,
solved with SAT13, and the solution restored — and are compared at every step.

Assumption literals and incremental solving are not in the original, so there
are no mem counts to compare. What is checked instead is that the answers are
right. Clauses are added a few at a time to random formulas and solved under
assumptions, against a routine that enumerates every assignment; and each
benchmark is split into four parts, solved cumulatively, and checked against
the answer of a freshly built solver. A first solve with no assumptions still
matches the original mem for mem.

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

Add more clauses to the same solver and solve again, and nothing is built from
scratch: the learned clauses, the activity scores, the old values, and the
literals that became true at level 0 all carry over. Given assumption literals,
the solver works under those assumptions, and when they cannot be satisfied
`Failed` reports which of them are to blame.

```go
st, err = s.Solve(ctx, x, y)   // solve assuming x and y
if st == sat.Unsat {
    fmt.Println(s.Failed())    // the guilty assumptions; empty means UNSAT regardless of them
}
s.AddClause(x.Not(), y.Not()) // add another clause
st, err = s.Solve(ctx)         // and solve again, keeping what was learned
```

Changing any parameter other than `Timeout` and `Doomsday` throws the kept
state away and builds from scratch.

Knuth's SAT12 preprocessing can be run first. The values of the variables it
eliminates come back after the solve, out of the erp data, so `Value` and
`Model` still answer in terms of the original variables.

```go
st, err := s.Simplify(ctx) // Unsat: proved by preprocessing alone, Sat: every clause went away, Unknown: clauses remain
st, err = s.Solve(ctx)     // solve the reduced clauses and restore the solution
fmt.Println(s.SimplifyStats())
s.WriteSimplified(w)       // the reduced clauses, shaped as the original sat12 prints them
s.WriteERP(w)              // the erp file, shaped as the original sat12 writes it
```

An answer of "unsatisfiable" can come with a certificate. Writing down the
learned clauses in order, as Knuth's `l` option does, gives a certificate of
unsatisfiability (Theorem G of §7.2.2.2): for each clause, setting all of its
literals false against the clauses before it and the original clauses makes
unit propagation reach a conflict.

```go
var proof bytes.Buffer
s.SetProof(&proof)         // write the learned clauses here (nil turns it off)
s.Params.LearnSave = 100   // the original's K option: clauses longer than this are not written
st, _ := s.Solve(ctx)      // if Unsat, proof is the certificate
```

You can also look at the trail just before each decision the solver makes —
Knuth's step C5, where the original printed with option `v`. The trail there is
the partial assignment that propagation has finished with.

```go
s.SetTrace(func(level int, trail []sat.Lit) { // nil turns it off
    fmt.Println(level, len(trail))
})
```

Clauses can be read from a file.

```go
f, _ := os.Open("foo.cnf")
err := s.ReadDIMACS(f) // or s.ReadKnuth(f)
```

The parameters are Knuth's command-line options. They can be given by the
original's option letters, as in `s.Params.Set("s3")`, or set in the fields
directly, as in `s.Params.Timeout = 1e9`. Reaching the mem limit returns
`sat.ErrTimeout`; a cancelled `context` returns `sat.Unknown` together with
`ctx.Err()`.

Literals follow Knuth: for variable k they are `2k` (positive) and `2k+1`
(negative). Variables are numbered in the order their names first appear. The
name of DIMACS variable k is `"k"`.

## Examples

```sh
go run ./examples/waerden -j 3 -k 3     # the van der Waerden number W(3,3)
go run ./examples/queens -n 8 -count    # count the solutions to n queens
go run ./examples/sudoku                # Inkala's sudoku, and a proof that its solution is unique
go run ./examples/life                  # running the Game of Life backwards
go run ./examples/factor -n 4294967297  # factoring by running a multiplier backwards
go run ./examples/hamsat -m 6 -n 6      # a closed knight's tour, found by adding cutset clauses
```

- **waerden** — the problem §7.2.2.2 opens with. Can 1..n be colored with two
  colors so that no j of them in arithmetic progression get the one color and
  no k of them in arithmetic progression get the other? Solve for growing n;
  the first n that comes out UNSAT is the van der Waerden number. It confirms
  W(3,3)=9, W(3,4)=18, W(3,5)=22, and W(4,4)=35, each in about a tenth of a
  second.
- **queens** — a companion to the example of the same name in the BDD package.
  SAT finds one solution for 100 queens in 0.2 seconds, but counting them means
  finding them one at a time, adding a clause that blocks each as it comes.
  Since what is learned is kept between solves, the 92 solutions for 8 queens
  take 0.01 seconds and the 724 for 10 queens take 0.25 (it was 23 seconds back
  when every call built the solver afresh). Even so it takes one solve per
  solution, which is a different road from the BDD, which counts them all at
  once.
- **sudoku** — 729 variables, 12,009 clauses. It solves Inkala's "world's
  hardest sudoku" in 360,000 mems, then adds a clause blocking the solution it
  found and solves again, proving that the solution is unique.
- **life** — finds an ancestor of a given pattern k generations back. It uses
  the most direct encoding there is, writing out all 512 assignments of a
  cell's nine neighbors as clauses, and every ancestor it finds is run forward
  again as a check. A pattern with no ancestor is a Garden of Eden. The default
  pattern spells `SAT`.
- **factor** — writes a multiplier circuit down as clauses by the Tseitin
  encoding and pins the product to N. It finds the Fermat number Euler split,
  F5 = 641 × 6700417, in a little over three seconds, and proves that
  2147483647 is prime — an UNSAT — in 2.6.
- **hamsat** — a port of the front and the back of HAMSAT (Algorithm
  7.2.2.4C), which Knuth wrote in April 2026. Clauses saying that every vertex
  has one arc out and one arc in give a cycle cover; when it comes back as
  several cycles, they are merged where they can be, and otherwise cutset
  clauses are added and the problem is solved again. What the original did with
  SAT13 built into it, this package's incremental solving does here. On
  twenty-four SGB graph files the answers all agreed with the original's. It
  shows that the Petersen graph has no Hamiltonian cycle in 7 rounds, and that
  GP(23,2) has none in 258.

## Building

To work on the `.gw` webs you need [GWEB](https://github.com/sjnam/gweb).

```sh
make          # tangle the .gw webs into Go and build
make test     # run the tests
make pdf      # typeset the literate documents
make check    # insist that the typesetting logs hold no warning at all
```

To test against the whole of Knuth's benchmark suite, unpack
[SATexamples.tgz](https://www-cs-faculty.stanford.edu/~knuth/programs/SATexamples.tgz)
and run something like `SATEXAMPLES=<that directory> go test ./...`.

## Files

- `knuth/`: Knuth's original CWEB programs (sat0w, sat8, sat11, sat11k, sat12,
  sat12-erp, sat13, dimacs-to-sat, sat-to-dimacs)
- `testdata/`: six small problems picked from SATexamples, each in both formats
- `taocp-7.2.2.2-exercises/`: careful readings, made with this package, of the
  §7.2.2.2 exercises that Knuth's news page asks readers to verify. There is an
  English report and a literate program for each exercise, and since every
  answer the solver gives is checked against a route that avoids SAT wherever
  one exists, the readings double as tests of the package.
