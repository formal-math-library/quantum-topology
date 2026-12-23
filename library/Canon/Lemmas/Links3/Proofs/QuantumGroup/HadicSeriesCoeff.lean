/-
The coefficients of the R-matrix series along a simple root.
-/
import Canon.Lemmas.Links3.QuantumGroup.QExponentialSeries
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries

/-!
# The series of the R-matrix along a simple root is a `q`-exponential

The proofs write the factor of the R-matrix of the `ℏ`-adic quantum group along a simple root `α i`
with the coefficients `q_i ^ (n (n - 1) / 2) / [n]_{q_i}!`.  They are the coefficients of the
`q`-exponential series with base `q_i⁻²`.

## Main results

* `Published3.Links.HadicSeriesCoeff.seriesCoeff_eq`
-/

namespace Published3.Links.HadicSeriesCoeff

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) {ι : Type*} (α : ι → Module.Dual ℂ 𝔥) (i : ι)

/-- The coefficients of the R-matrix series along `α i` are those of the `q`-exponential series with
base `q_i⁻²`, where `q_i = q ^ ((α i, α i) / 2)`. -/
theorem seriesCoeff_eq (n : ℕ) :
    seriesCoeff B α i n =
      coeff n (qExpSeries (((hadicPow (B (α i) (α i) / 2) ^ 2)⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)) := by
  have h := constantCoeff_qFactorial_hadicPow_ne_zero (B (α i) (α i) / 2) n
  rw [seriesCoeff, ← Nat.choose_two_right, ← coeff_qExpSeries_mul_qFactorial _ n
    (isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)), mul_assoc,
    PowerSeries.mul_inv_cancel _ h, mul_one]

end Published3.Links.HadicSeriesCoeff
