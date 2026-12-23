import Canon.KnotsQuivers.Specialization
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Coefficients of a specialised motivic series

The coefficient of `x ^ r` in `KnotsQuivers.specializedSeries C c` is the finite sum over the
dimension vectors of total `r`.
-/

noncomputable section

namespace KnotsQuivers

open Finset Homfly

/-- The inclusion of `ℚ(q)` sends the variable to `q`. -/
theorem ofQ_X : AQField.ofQ RatFunc.X = (AQField.q : AQField) := by
  rw [← RatFunc.algebraMap_X]
  simp [AQField.ofQ]

/-- No positive power of `q` is one in `ℚ(a, q)`. -/
theorem aq_q_pow_ne_one (n : ℕ) (hn : 0 < n) : (AQField.q : AQField) ^ n ≠ 1 := by
  intro h
  have h' : (Polynomial.X : Polynomial ℚ) ^ n = 1 :=
    AQField.aeval_q_injective (by simpa using h)
  have := congrArg Polynomial.natDegree h'
  simp at this
  omega

/-- The coefficient of `x ^ r` in the specialised motivic series. -/
theorem coeff_specializedSeries {σ : Type*} [Fintype σ] [DecidableEq σ] (C : Matrix σ σ ℤ)
    (c : σ → AQField) (r : ℕ) :
    PowerSeries.coeff r (specializedSeries C c) =
      ∑ d ∈ (univ : Finset σ).finsuppAntidiag r,
        (-(AQField.q : AQField)) ^ quadraticForm C d * (∏ i, c i ^ d i) /
          ∏ i, qPochhammerSelf ((AQField.q : AQField) ^ 2) (d i) := by
  rw [specializedSeries, PowerSeries.coeff_mk]
  congr!

end KnotsQuivers
