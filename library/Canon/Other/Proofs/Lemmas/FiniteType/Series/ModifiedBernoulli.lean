import Canon.Other.Proofs.FiniteType.Wheeling.ModifiedBernoulli
import Canon.Other.Proofs.Lemmas.FiniteType.Series.Log

/-!
# The modified Bernoulli numbers as coefficients of a logarithm
-/

namespace Canon.FiniteType

open PowerSeries

/-- The series `sinh (x/2) / (x/2)` has constant term `1`. -/
theorem constantCoeff_sinhHalfDivHalf : constantCoeff sinhHalfDivHalf = 1 := by
  simp [sinhHalfDivHalf, ← coeff_zero_eq_constantCoeff_apply]

/-- The modified Bernoulli numbers are the coefficients of `½ log (sinh (x/2) / (x/2))`, with
Mathlib's logarithm of a power series. -/
theorem modifiedBernoulli_eq_coeff_logOf (n : ℕ) :
    modifiedBernoulli n = coeff n ((1 / 2 : ℚ) • logOf sinhHalfDivHalf) := by
  rw [modifiedBernoulli, map_smul, smul_eq_mul, coeff_logOf_eq_sum constantCoeff_sinhHalfDivHalf]

end Canon.FiniteType
