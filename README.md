# CS 440 MP3: MiniML Semantics

## Goals

- Read operational semantic rules precisely, and implement them faithfully in
  an interpreter.
- Understand how the choice of environment (lexical, calling, captured, or
  stored with an argument) determines what a program means.
- Gain experience with language constructs you may not have seen before, whose
  behavior is defined entirely by their rules.

## Overview

In this machine problem you'll extend the MiniML interpreter from class with
six new constructs. Some will be familiar from OCaml, but most are not, and
that's deliberate: we specify every construct *only* by its big-step semantic
rules, plus the error to raise when no rule applies. Your job is to read each
rule carefully and implement exactly what it says. When your intuition and the
rules disagree, the rules win.

The six constructs are:

1. `&&` and `||`, the boolean operators.
2. `let rec`, for defining recursive functions.
3. `dfun`, for defining *dynamically scoped* functions.
4. Capture lists (`fun [y, z] x -> e`), for defining functions that capture
   only some of their lexical environment.
5. `lfun`, for defining *call-by-name* functions, which don't evaluate their
   arguments before the call.
6. `for` loops that compute a value without mutating anything.

We've already updated the lexer, parser, and AST to support all of them, so
all your work goes in `lib/eval.ml`.

## The MiniML Interpreter

### Getting Started

The starter code in `lib/eval.ml` is the lexically scoped MiniML interpreter
from class. You can try it out in a read-eval-print loop (REPL) by running:

```
dune exec bin/main.exe
```

Enter one expression per line, and a blank line to quit:

```text
> let y = 5 in let f = fun x -> x + y in let y = 6 in f 10
15
> (fun x -> x) && true
Runtime Error: Invalid bop operands
```

You can also experiment in `utop` by running `dune utop` in the repository
directory, then entering `open Mp3.Eval;;`. E.g., `eval (parse "1 + 2") []`.

A few notes on MiniML syntax:

- The binary operators are `+`, `*`, `<=`, `&&`, and `||`. There is no
  subtraction, so add a negative number instead: `n + -1`.
- A `-` immediately followed by digits is part of an integer literal. This
  means that `n -1` parses as the application `n (-1)`, not as arithmetic.
- As in OCaml, application binds more tightly than any binary operator, and the
  body of a function (or `let`, or `if`) extends as far to the right as
  possible. Use parentheses when in doubt.
- Functions with multiple parameters are desugared into nested
  single-parameter functions by the parser, as we saw in class: `fun x y -> e`
  becomes `Fun ("x", Fun ("y", e))`. The same is true for `dfun` and `lfun`.

### Notation

We use the big-step, environment-model notation from class. The judgment

```math
\sigma \vdash e \Downarrow v
```

means "under environment $`\sigma`$, expression $`e`$ evaluates to value
$`v`$". $`\sigma(x)`$ is the value bound to $`x`$ in $`\sigma`$ (undefined if
$`x`$ is unmapped), and $`\sigma[x \mapsto v]`$ is $`\sigma`$ extended with a
binding from $`x`$ to $`v`$. Below, $`i`$ ranges over integers, $`b`$ over the
booleans $`\text{true}`$ and $`\text{false}`$, and $`v`$ over all values.

Conditions written to the right of a rule are *side conditions*: they must
hold for the rule to apply, but they aren't judgments, so they have no
derivations of their own.

### The Starting Rules

Here are the rules the provided interpreter already implements. Values are
integers, booleans, and closures:

```math
v ::= i \mid b \mid [\![\text{fun }x \to e, \sigma]\!]
```

```math
\text{INT} \quad \frac{}{\sigma \vdash i \Downarrow i}
```

```math
\text{BOOL} \quad \frac{}{\sigma \vdash b \Downarrow b}
```

```math
\text{VAR} \quad \frac{}{\sigma \vdash x \Downarrow \sigma(x)}
```

```math
\text{BOP} \quad \frac{\sigma \vdash e_1 \Downarrow v_1 \quad \sigma \vdash e_2 \Downarrow v_2}{\sigma \vdash e_1 \oplus e_2 \Downarrow r} \quad r = v_1 \oplus v_2,\ \oplus \in \{+, *, \leq\}
```

```math
\text{IF-T} \quad \frac{\sigma \vdash e_1 \Downarrow \text{true} \quad \sigma \vdash e_2 \Downarrow v_2}{\sigma \vdash \text{if } e_1 \text{ then } e_2 \text{ else } e_3 \Downarrow v_2}
```

```math
\text{IF-F} \quad \frac{\sigma \vdash e_1 \Downarrow \text{false} \quad \sigma \vdash e_3 \Downarrow v_3}{\sigma \vdash \text{if } e_1 \text{ then } e_2 \text{ else } e_3 \Downarrow v_3}
```

```math
\text{LET} \quad \frac{\sigma \vdash e_1 \Downarrow v_1 \quad \sigma[x \mapsto v_1] \vdash e_2 \Downarrow v_2}{\sigma \vdash \text{let } x = e_1 \text{ in } e_2 \Downarrow v_2}
```

```math
\text{CLOSURE} \quad \frac{}{\sigma \vdash \text{fun }x \to e \Downarrow [\![\text{fun }x \to e, \sigma]\!]}
```

```math
\text{APP} \quad \frac{\sigma \vdash e_1 \Downarrow [\![\text{fun }x \to e, \sigma']\!] \quad \sigma \vdash e_2 \Downarrow v_2 \quad \sigma'[x \mapsto v_2] \vdash e \Downarrow v}{\sigma \vdash e_1\ e_2 \Downarrow v}
```

In `eval.ml`, the value $`[\![\text{fun }x \to e, \sigma]\!]`$ is
represented as `Closure (x, e, sigma)`. We've also already added the value
constructors you'll need for later exercises to the `value` type; we'll
introduce each one when you need it.

### Stuck Expressions and Runtime Errors

An expression is *stuck* when no rule lets us derive a value for it, e.g.,
`true + 1` (BOP's side condition is undefined) or `5 10` (APP needs a
function). As in class, the rules say nothing about stuck expressions; your
interpreter must detect them and raise a `RuntimeError` with one of the
following messages:

| When                                                     | Raise                                 |
| -------------------------------------------------------- | ------------------------------------- |
| A variable is unmapped                                   | `RuntimeError "Unbound variable"`     |
| The operands of a binary operator are the wrong kind     | `RuntimeError "Invalid bop operands"` |
| The guard of an `if` isn't a boolean                     | `RuntimeError "Invalid guard"`        |
| An application's operator isn't a function value         | `RuntimeError "Invalid application"`  |
| The bounds of a `for` loop aren't integers (Exercise 6)  | `RuntimeError "Invalid loop bounds"`  |

The first four are already raised by the provided code; the last is new.

The premises of a big-step rule are unordered, but your implementation has to
pick an order. When a rule has several premises, evaluate them from left to
right, as the provided code does. (This only affects which error is reported
when more than one thing goes wrong, which our tests don't check.)

## Exercises

### Exercise 1: `&&` and `||`

The parser turns `e₁ && e₂` into `Binop (And, e₁, e₂)` and `e₁ || e₂` into
`Binop (Or, e₁, e₂)`. Here are their rules:

```math
\text{AND-F} \quad \frac{\sigma \vdash e_1 \Downarrow \text{false}}{\sigma \vdash e_1 \mathbin{\&\&} e_2 \Downarrow \text{false}}
```

```math
\text{AND-T} \quad \frac{\sigma \vdash e_1 \Downarrow \text{true} \quad \sigma \vdash e_2 \Downarrow b}{\sigma \vdash e_1 \mathbin{\&\&} e_2 \Downarrow b}
```

```math
\text{OR-T} \quad \frac{\sigma \vdash e_1 \Downarrow \text{true}}{\sigma \vdash e_1 \mathbin{||} e_2 \Downarrow \text{true}}
```

```math
\text{OR-F} \quad \frac{\sigma \vdash e_1 \Downarrow \text{false} \quad \sigma \vdash e_2 \Downarrow b}{\sigma \vdash e_1 \mathbin{||} e_2 \Downarrow b}
```

Note that these are separate rules, not instances of BOP. Read their premises
carefully, and compare them with BOP's.

If no rule applies, raise `RuntimeError "Invalid bop operands"`.

```text
> 1 <= 2 && 2 <= 3
true
> false || false
false
> false && (true + 1)
false
> true && (true + 1)
Runtime Error: Invalid bop operands
```

### Exercise 2: `let rec`

Under lexical scoping, a function defined with `let` can't call itself: its
closure captures the environment in effect *before* the `let` binds its name.
The `let rec` form fixes this:

```text
let rec f = fun x -> e₁ in e₂
```

The parser turns this into `LetRec (f, x, e₁, e₂)`. The right-hand side must
be a `fun` (the parser rejects anything else), and if it has several
parameters, the parser desugars the rest into $`e_1`$. E.g., `let rec f = fun x y
-> e in e'` becomes `LetRec ("f", "x", Fun ("y", e), e')`.

Here is its rule:

```math
\text{LETREC} \quad \frac{\sigma' \vdash e_2 \Downarrow v}{\sigma \vdash \text{let rec } f = \text{fun }x \to e_1 \text{ in } e_2 \Downarrow v} \quad \sigma' = \sigma[f \mapsto [\![\text{fun }x \to e_1, \sigma']\!]]
```

The side condition defines the environment $`\sigma'`$ in terms of itself:
$`\sigma'`$ binds $`f`$ to a closure whose environment is $`\sigma'`$
itself.

OCaml can build a cyclic structure like this directly, because `let rec` in
OCaml can define recursive *values* as well as recursive functions, as long as
the right-hand side is built from constructors and the recursive reference
appears inside one of them. E.g., the following defines an infinite list of
ones:

```ocaml
let rec ones = 1 :: ones
```

You can't call a function (like `update`) on the right-hand side of such a
definition, though. For the precise restrictions, see "Recursive definitions
of values" in the OCaml manual
(<https://ocaml.org/manual/latest/letrecvalues.html>).

```text
> let rec fact = fun n -> if n <= 0 then 1 else n * fact (n + -1) in fact 5
120
> let rec pow = fun b e -> if e <= 0 then 1 else b * pow b (e + -1) in pow 2 10
1024
> (let rec f = fun x -> x in f) 1 + f 1
Runtime Error: Unbound variable
```

### Exercise 3: Dynamically Scoped Functions

In class, we saw that whether a function's body is evaluated in its lexical
environment or in its calling environment is decided by a single symbol in
APP. MiniML functions are lexically scoped, but for this exercise, you'll add
a second kind of function to the language, which is dynamically scoped:

```text
dfun x -> e
```

The parser turns this into `DFun (x, e)`. A `dfun` evaluates to a
*dynamic function value* that, like the function values in our first
(dynamically scoped) version of MiniML, doesn't carry an environment. Values
now include:

```math
v ::= \ldots \mid [\![\text{dfun }x \to e]\!]
```

In `eval.ml`, $`[\![\text{dfun }x \to e]\!]`$ is represented as
`DynFun (x, e)`. Here are the new rules:

```math
\text{DFUN} \quad \frac{}{\sigma \vdash \text{dfun }x \to e \Downarrow [\![\text{dfun }x \to e]\!]}
```

```math
\text{APP-DYN} \quad \frac{\sigma \vdash e_1 \Downarrow [\![\text{dfun }x \to e]\!] \quad \sigma \vdash e_2 \Downarrow v_2 \quad \sigma[x \mapsto v_2] \vdash e \Downarrow v}{\sigma \vdash e_1\ e_2 \Downarrow v}
```

Note that APP and APP-DYN apply to the same syntax, $`e_1\ e_2`$. Which rule
applies depends on the value $`e_1`$ evaluates to. Both kinds of function can be
used in the same program.

```text
> let y = 5 in let f = dfun x -> x + y in let y = 6 in f 10
16
> let fact = dfun n -> if n <= 1 then 1 else n * fact (n + -1) in fact 5
120
> let f = (let y = 5 in dfun x -> x + y) in f 10
Runtime Error: Unbound variable
```

Multi-parameter `dfun`s are desugared just like `fun`s: `dfun x y -> e`
becomes `DFun ("x", DFun ("y", e))`. Before you try `(dfun x y -> x + y) 1 2`,
work out what the rules say it should evaluate to.

### Exercise 4: Capture Lists

A closure captures its *entire* lexical environment. Some languages let the
programmer choose which variables a function captures instead. (E.g., a C++
lambda expression starts with a *capture list*.) For this exercise, you'll add
capture lists to MiniML:

```text
fun [y₁, ..., yₙ] x -> e
```

The parser turns this into `FunCap ([y₁; ...; yₙ], x, e)`. The list may be
empty (`fun [] x -> e`). Here is the rule:

```math
\text{CLOSURE-CAP} \quad \frac{}{\sigma \vdash \text{fun }[y_1, \ldots, y_n]\ x \to e \Downarrow [\![\text{fun }x \to e, \{y_1 \mapsto \sigma(y_1), \ldots, y_n \mapsto \sigma(y_n)\}]\!]}
```

The result is an ordinary closure, so you don't need a new value or a new
application rule. $`\{y_1 \mapsto \sigma(y_1), \ldots, y_n \mapsto \sigma(y_n)\}`$
is the environment that maps each $`y_i`$ to its value in $`\sigma`$, and
nothing else.

When a function with a capture list has several parameters, only the outermost
function has a capture list. E.g., `fun [y] x z -> e` becomes `FunCap (["y"],
"x", Fun ("z", e))`.

```text
> let y = 5 in let f = fun [y] x -> x + y in let y = 6 in f 10
15
> let y = 5 in let z = 1 in (fun [y] x -> x + z) 10
Runtime Error: Unbound variable
> let f = fun [q] x -> x in 5
Runtime Error: Unbound variable
```

### Exercise 5: Call-by-Name Functions

MiniML, like OCaml, is *call-by-value*: APP evaluates a function's argument to
a value before evaluating its body. For this exercise, you'll add *call-by-name*
functions, which pass their arguments unevaluated:

```text
lfun x -> e
```

The parser turns this into `LFun (x, e)`. An `lfun` evaluates to a closure, as
`fun` does. But when it's applied, its parameter is bound to a *thunk*
instead of a value. A thunk, written $`\langle e, \sigma \rangle`$, pairs the
unevaluated argument expression with an environment to evaluate it in. Each time the parameter is
used, the thunk is evaluated.

Values now include:

```math
v ::= \ldots \mid [\![\text{lfun }x \to e, \sigma]\!]
```

A thunk is *not* a value, since no expression evaluates to one. But from now
on, an environment may map a variable to either a value or a thunk.

In `eval.ml`, $`[\![\text{lfun }x \to e, \sigma]\!]`$ is represented as
`LClosure (x, e, sigma)`, and $`\langle e, \sigma \rangle`$ as
`Thunk (e, sigma)`. (We've put `Thunk` in the `value` type so that it
can be stored in an `env`, but `eval` must never return one.) Here are the new
rules:

```math
\text{LFUN} \quad \frac{}{\sigma \vdash \text{lfun }x \to e \Downarrow [\![\text{lfun }x \to e, \sigma]\!]}
```

```math
\text{APP-NAME} \quad \frac{\sigma \vdash e_1 \Downarrow [\![\text{lfun }x \to e, \sigma']\!] \quad \sigma'[x \mapsto \langle e_2, \sigma \rangle] \vdash e \Downarrow v}{\sigma \vdash e_1\ e_2 \Downarrow v}
```

```math
\text{VAR-THUNK} \quad \frac{\sigma' \vdash e \Downarrow v}{\sigma \vdash x \Downarrow v} \quad \sigma(x) = \langle e, \sigma' \rangle
```

We also need to restrict the original VAR rule, so that it doesn't apply to
thunks:

```math
\text{VAR} \quad \frac{}{\sigma \vdash x \Downarrow \sigma(x)} \quad \sigma(x) \text{ is a value}
```

Pay close attention to which environment each premise uses, and to which
environment is stored in the thunk.

```text
> (lfun x -> 0) (true + 1)
0
> (lfun x -> x + x) 21
42
> (lfun x -> x) (true + 1)
Runtime Error: Invalid bop operands
> let y = 1 in let f = lfun x -> (let y = 100 in x) in f y
1
```

An argument that's never used is never evaluated, even if evaluating it would
never terminate:

```text
> (lfun x -> 0) ((fun x -> x x) (fun x -> x x))
0
```

(Try this with `fun` in place of `lfun` if you like, but be ready to press
Ctrl-C.) This should remind you of normal-order evaluation in the lambda
calculus, from MP2.

Haskell's lazy evaluation goes one step further than call-by-name. It's
*call-by-need*: the first time a thunk is evaluated, its value is saved, so
later uses don't evaluate it again. Without side effects, the two strategies
always produce the same results, so the difference only shows up in running
time.

### Exercise 6: `for` Loops

Our last construct is a loop that computes a result without mutating any
variables:

```text
for i = e₁ to e₂ with acc = e₀ do e₃ done
```

`i` and `acc` are variable names, bound only in the body $`e_3`$. The parser turns
this into `For (i, e₁, e₂, acc, e₀, e₃)`. E.g., this sums the integers from 1
to 10:

```text
> for i = 1 to 10 with acc = 0 do acc + i done
55
```

To specify the loop, we need a second, *auxiliary* judgment, which describes
running the loop once its bounds and initial accumulator have been evaluated:

```math
\sigma \vdash \text{loop } i = n_1 \text{ to } n_2 \text{ with } \mathit{acc} = a \text{ do } e \Downarrow v
```

It means "under $`\sigma`$, running body $`e`$ with $`i`$ ranging from integer
$`n_1`$ to integer $`n_2`$, and with the accumulator $`\mathit{acc}`$ starting
at value $`a`$, produces $`v`$". `loop` isn't MiniML syntax: the judgment only appears in derivations.
Here are the rules:

```math
\text{FOR} \quad \frac{\sigma \vdash e_1 \Downarrow n_1 \quad \sigma \vdash e_2 \Downarrow n_2 \quad \sigma \vdash e_0 \Downarrow a \quad \sigma \vdash \text{loop } i = n_1 \text{ to } n_2 \text{ with } \mathit{acc} = a \text{ do } e_3 \Downarrow v}{\sigma \vdash \text{for } i = e_1 \text{ to } e_2 \text{ with } \mathit{acc} = e_0 \text{ do } e_3 \text{ done} \Downarrow v}
```

```math
\text{LOOP-DONE} \quad \frac{}{\sigma \vdash \text{loop } i = n \text{ to } m \text{ with } \mathit{acc} = a \text{ do } e \Downarrow a} \quad n > m
```

```math
\text{LOOP-STEP} \quad \frac{\sigma[i \mapsto n][\mathit{acc} \mapsto a] \vdash e \Downarrow a' \quad \sigma \vdash \text{loop } i = n+1 \text{ to } m \text{ with } \mathit{acc} = a' \text{ do } e \Downarrow v}{\sigma \vdash \text{loop } i = n \text{ to } m \text{ with } \mathit{acc} = a \text{ do } e \Downarrow v} \quad n \leq m
```

E.g., to evaluate `for i = 1 to 2 with acc = 0 do acc + i done` under
$`\sigma`$, FOR evaluates the bounds and accumulator, then needs to derive:

```math
\sigma \vdash \text{loop } i = 1 \text{ to } 2 \text{ with } \mathit{acc} = 0 \text{ do } \mathit{acc} + i \Downarrow v
```

1. LOOP-STEP applies (since $`1 \leq 2`$). Its first premise evaluates the body
   under $`\sigma[i \mapsto 1][\mathit{acc} \mapsto 0]`$, giving 1, so its
   second premise needs $`\sigma \vdash \text{loop } i = 2 \text{ to } 2 \text{ with } \mathit{acc} = 1 \text{ do } \mathit{acc} + i \Downarrow v`$.
2. LOOP-STEP applies again ($`2 \leq 2`$). The body evaluates to 3 under
   $`\sigma[i \mapsto 2][\mathit{acc} \mapsto 1]`$, so we need
   $`\sigma \vdash \text{loop } i = 3 \text{ to } 2 \text{ with } \mathit{acc} = 3 \text{ do } \mathit{acc} + i \Downarrow v`$.
3. LOOP-DONE applies ($`3 > 2`$), so $`v = 3`$.

An auxiliary judgment translates naturally into a recursive helper function in
your implementation, whose arguments are the parts of the judgment that change
from one derivation step to the next.

If the bounds don't evaluate to integers, raise `RuntimeError "Invalid loop
bounds"`.

```text
> for i = 1 to 5 with acc = 1 do acc * i done
120
> for i = 5 to 1 with acc = 7 do acc + i done
7
> let i = 5 in (for i = 1 to 3 with acc = 0 do acc + i done) + i
11
> for i = true to 3 with acc = 0 do acc done
Runtime Error: Invalid loop bounds
```

## Testing

We've included tests in `test/test_mp3.ml`. To build your code and run all the
tests, do:

```
dune test
```

The tests are organized into groups, one for each exercise, plus a group of
regression tests for the features the provided interpreter already supports
(so you'll notice if you accidentally break one). To list all the tests, do:

```
dune exec test/test_mp3.exe -- -list-test
```

To run just the tests in a single group, pass its prefix to `-only-test`. E.g.,
to run only the `lfun` tests:

```
dune exec test/test_mp3.exe -- -only-test mp3:4:lfun
```

Many of the tests are chosen to distinguish an implementation that follows the
rules from one that follows your intuition about how a construct "should"
work. When a test fails, work out what the rules say the result should be (a
derivation on paper can help) before you change your code.

We recommend testing each exercise as you complete it, rather than waiting
until the end. Note that we may use additional test cases when evaluating your
work after submission, so passing all the provided tests does not guarantee
full credit.

## Grading

- 6 points: E1. `&&` and `||`
- 10 points: E2. `let rec`
- 10 points: E3. Dynamically Scoped Functions
- 8 points: E4. Capture Lists
- 14 points: E5. Call-by-Name Functions
- 12 points: E6. `for` Loops
- 4 points: Completed REPORT.md

Total: 64 points

Code that does not compile will receive no credit, so make sure that `dune
build` succeeds before you submit. Without a completed REPORT.md, we will not
evaluate your submission.

## Submission

Complete the `REPORT.md` template. Mark the boxes in the self-evaluation
checklist that apply to your work, then edit the "Summary and Reflection"
section. *If you don't complete the report file, we will not evaluate your
submission.*

When you are done with your work, commit all your changes and push them to your
repository on GitHub.

Pushing alone does not submit your work: grading is triggered by a Git tag. Tag
your final commit `submission1` and push the tag. From the command line:

```
git tag submission1
git push origin submission1
```

In GitHub Desktop, open the History tab, right-click your latest commit, choose
"Create Tag...", and then click "Push origin" (the tag isn't pushed until your
next push). Autograding results appear in the "Actions" tab of your repository.

If you make further changes and want to resubmit, commit and push as usual, then
create and push a new, incremented tag (`submission2`, `submission3`, and so
on). We grade your most recent `submissionN` tag, so never delete or reuse a tag
name you've already pushed.

Remember that you can check if your submission was successful by viewing your
GitHub repository page and confirming that both your commits and your tag are
there.
