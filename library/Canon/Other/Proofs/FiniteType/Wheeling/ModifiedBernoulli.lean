import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Modified Bernoulli numbers

The coefficients of the power series `½ log (sinh (x/2) / (x/2))`, which are the coefficients of
the wheels element.
-/

namespace Canon.FiniteType

open PowerSeries
open scoped Nat

/-- The power series `sinh (x/2) / (x/2) = ∑ x^{2k} / (2^{2k} (2k+1)!)`. -/
noncomputable def sinhHalfDivHalf : ℚ⟦X⟧ :=
  .mk fun n ↦ if Even n then 1 / ((2 : ℚ) ^ n * (n + 1)!) else 0

/-- The modified Bernoulli number `b_n`: the coefficient of `x^n` in the formal Taylor series of
`½ log S(x)`, where `S(x) = sinh (x/2) / (x/2)`. Here `log S = ∑_{k ≥ 1} (-1)^{k+1} (S - 1)^k / k`,
of which only the terms with `k ≤ n` contribute to the coefficient of `x^n`.


-/
noncomputable def modifiedBernoulli (n : ℕ) : ℚ :=
  1 / 2 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) / k * coeff n ((sinhHalfDivHalf - 1) ^ k)

end Canon.FiniteType
