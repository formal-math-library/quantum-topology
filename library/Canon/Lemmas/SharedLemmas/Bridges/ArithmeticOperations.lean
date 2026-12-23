import Canon.Computability.RandomAccessMachine
import Canon.Lemmas.RAM.Code

/-!
# The arithmetic operations of random access machines

The lemmas on programs for random access machines name the four arithmetic operations by `RAM.Op`.
The official list is `Computability.RAM.ArithOp`. The two lists correspond one to one, and
corresponding operations have the same result on all integers, or none for a quotient by zero. This
property determines the correspondence.
-/

namespace SharedLemmas

open Computability.RAM (ArithOp)

/-- The correspondence of the operations with the official ones. -/
def arithOpEquiv : RAM.Op ≃ ArithOp where
  toFun
    | .add => .add
    | .sub => .sub
    | .mul => .mul
    | .div => .div
  invFun
    | .add => .add
    | .sub => .sub
    | .mul => .mul
    | .div => .div
  left_inv o := by cases o <;> rfl
  right_inv o := by cases o <;> rfl

/-- Corresponding operations are defined on the same pairs of integers and have the same result
there. -/
theorem apply_arithOpEquiv (o : RAM.Op) (x y : ℤ) :
    (arithOpEquiv o).apply x y = if o.defined x y then some (o.eval x y) else none := by
  cases o <;> simp [arithOpEquiv, ArithOp.apply, RAM.Op.defined, RAM.Op.eval]

/-- An official operation with the same results as an operation `o` is the one that corresponds to
`o`. -/
theorem eq_arithOpEquiv {o : RAM.Op} {p : ArithOp}
    (h : ∀ x y, p.apply x y = if o.defined x y then some (o.eval x y) else none) :
    p = arithOpEquiv o := by
  have h₁ := (h 7 2).trans (apply_arithOpEquiv o 7 2).symm
  cases p <;> cases o <;> first | rfl | exact absurd h₁ (by decide)

end SharedLemmas
