import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Totally positive elements
-/

namespace Canon

/-- An element of a field of characteristic zero is totally positive if it is algebraic over `ℚ`
and each complex root of its minimal polynomial, that is, each of its Galois conjugates, is a
positive real number.


-/
def IsTotallyPositive {k : Type*} [Field k] [CharZero k] (α : k) : Prop :=
  IsAlgebraic ℚ α ∧
    ∀ w : ℂ, Polynomial.aeval w (minpoly ℚ α) = 0 → w.im = 0 ∧ 0 < w.re

end Canon
