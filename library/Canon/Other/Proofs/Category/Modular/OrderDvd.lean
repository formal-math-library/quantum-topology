import Mathlib.Algebra.CharZero.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Algebra.Basic

/-!
# Roots of unity whose order divides an algebraic number
-/

namespace Canon

/-- `ζ` is a root of unity whose order divides `a`: `ζ` has finite multiplicative order `n` and
`a / n` is an algebraic integer. Divisibility is thus taken in the ring of all algebraic
integers.


-/
def HasOrderDvd {K : Type*} [Field K] [CharZero K] (ζ a : K) : Prop :=
  IsOfFinOrder ζ ∧ IsIntegral ℤ (a / (orderOf ζ : K))

end Canon
