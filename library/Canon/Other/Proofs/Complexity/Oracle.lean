import Mathlib.Computability.TuringMachine.Computable
import Canon.Other.Proofs.Complexity.Problem

/-!
# Oracle machines and polynomial-time Turing reductions

An oracle machine is a stack machine of Mathlib (`Turing.FinTM2`) with a query stack, an answer
stack and a query label (`OracleProgram`), run by a step that calls the oracle
(`OracleProgram.step`). A Turing reduction from `A` to `B` is one oracle machine that solves `A`
in polynomial time with the help of any function that solves `B`.
-/

namespace Canon.Complexity

open StateTransition Turing

/-- The program of a deterministic oracle machine: a finite stack machine on bit strings with two
different distinguished stacks, for queries and for answers, a query label and a resume label.
It says where queries and answers stand; what it does with an oracle is `OracleProgram.step`.


-/
structure OracleProgram extends TM2ComputableAux Bool Bool where
  /-- The stack on which queries are written. -/
  queryStack : tm.K
  /-- The stack on which the oracle writes its answers. -/
  answerStack : tm.K
  /-- An answer never is a query by itself: it has to be copied. -/
  queryStack_ne_answerStack : queryStack ≠ answerStack
  /-- The query stack holds bits. -/
  queryAlphabet : tm.Γ queryStack ≃ Bool
  /-- The answer stack holds bits. -/
  answerAlphabet : tm.Γ answerStack ≃ Bool
  /-- The label at which the oracle is consulted. -/
  queryLabel : tm.Λ
  /-- The label at which the machine goes on after an answer. -/
  resumeLabel : tm.Λ

namespace OracleProgram

open scoped Classical in
/-- One step of an oracle machine with oracle `O`. At the query label the content `q` of the query
stack is erased, the content of the answer stack is replaced by `O q` and the machine moves to the
resume label, all in this single step; elsewhere the machine follows its program.



-/
noncomputable def step (M : OracleProgram) (O : List Bool → List Bool) (c : M.tm.Cfg) :
    Option M.tm.Cfg :=
  if c.l = some M.queryLabel then
    some
      { l := some M.resumeLabel
        var := c.var
        stk := Function.update (Function.update c.stk M.queryStack []) M.answerStack
          ((O ((c.stk M.queryStack).map M.queryAlphabet)).map M.answerAlphabet.symm) }
  else M.tm.step c

/-- With oracle `O`, the machine on input `x` halts within `t` steps with `y` on its output stack.



-/
def OutputsWithin (M : OracleProgram) (O : List Bool → List Bool) (x y : List Bool) (t : ℕ) :
    Prop :=
  ∃ c : M.tm.Cfg, c.l = none ∧ (c.stk M.tm.k₁).map M.outputAlphabet = y ∧
    Nonempty (EvalsToInTime (M.step O) (initList M.tm (x.map M.inputAlphabet.symm)) (some c) t)

end OracleProgram

/-- `A` is polynomial-time Turing reducible to `B`: there are one oracle machine and one polynomial
such that, with every oracle that solves `B`, the machine halts on every promised input of `A`
with an acceptable answer within the polynomial of the input length.



-/
def PolyTimeTuringReducible (A B : Problem) : Prop :=
  ∃ (M : OracleProgram) (p : Polynomial ℕ), ∀ O : List Bool → List Bool, B.IsSolvedBy O →
    ∀ x, A.Promise x → ∃ y, A.Acceptable x y ∧ M.OutputsWithin O x y (p.eval x.length)

end Canon.Complexity
