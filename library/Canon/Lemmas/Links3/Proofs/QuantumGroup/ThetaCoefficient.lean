/-
The coefficients of the quasi-R-matrix of quantum `sl₂`.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.SharedLemmas.Switch.ThetaCoefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Coproduct
import Mathlib.RingTheory.LaurentSeries

/-!
# The coefficients of the quasi-R-matrix of quantum `sl₂`

The official coefficient `QuantumSl2.thetaCoeff m` of `F ^ m ⊗ E ^ m` is a power series in `h`, for
the parameter `v = exp (h / 2)`.  The coefficient `Canon.QuantumGroup.quasiRCoefficient p m` of the
proofs is an element of a field, for any unit `p` of that field.

## Main results

* `Published3.Links.thetaCoeff_eq_quasiRCoefficient`: in the field of Laurent series in `h` the
  official coefficient is that of the proofs at `p = exp (h / 2)`.
* `Published3.Links.map_thetaCoeff_eq_quasiRCoefficient`: a homomorphism from the power series to a
  field takes the official coefficient to that of the proofs at the image of `exp (h / 2)`.
-/

open PowerSeries QuantumSl2
open scoped LaurentSeries

namespace Published3.Links

variable {K : Type*} [Field K]

/-- The coefficient of the proofs, written as `p^(m choose 2) (p - p⁻¹)^m / [m]!`. -/
theorem quasiRCoefficient_eq_thetaCoeff (p : Kˣ) (m : ℕ) :
    Canon.QuantumGroup.quasiRCoefficient p m = Crystal.thetaCoeff p m := by
  have hm : m * (m + 1) / 2 = m.choose 2 + m := by
    have h := (m + 1).choose_two_right
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_sub_cancel] at h
    rw [mul_comm, ← h, add_comm]
  have hp : (p : K) * (1 - (((p ^ 2)⁻¹ : Kˣ) : K)) = (p : K) - ((p⁻¹ : Kˣ) : K) := by
    rw [mul_sub, mul_one, ← Units.val_mul]
    congr 2
    rw [pow_two, mul_inv, mul_inv_cancel_left]
  rw [Canon.QuantumGroup.quasiRCoefficient, Crystal.thetaCoeff, QuantumGroup.otherQFactorial_eq, hm,
    pow_add, mul_assoc ((p : K) ^ m.choose 2), ← mul_pow, hp, Units.val_pow_eq_pow_val]

/-- A homomorphism `φ` from the power series to a field takes the official coefficient to the
coefficient of the proofs at the parameter `φ (exp (h / 2))`. -/
theorem map_thetaCoeff_eq_quasiRCoefficient (φ : ℚ⟦X⟧ →+* K) (m : ℕ) :
    φ (thetaCoeff m) =
      Canon.QuantumGroup.quasiRCoefficient (Units.map (φ : ℚ⟦X⟧ →* K) vUnit) m := by
  rw [SharedLemmas.map_thetaCoeff, quasiRCoefficient_eq_thetaCoeff]

/-- **The coefficients agree.**  In the field of Laurent series in `h` the official coefficient is
the coefficient of the proofs at the parameter `exp (h / 2)`. -/
theorem thetaCoeff_eq_quasiRCoefficient (m : ℕ) :
    (thetaCoeff m : ℚ⸨X⸩) = Canon.QuantumGroup.quasiRCoefficient
      (Units.map (HahnSeries.ofPowerSeries ℤ ℚ : ℚ⟦X⟧ →* ℚ⸨X⸩) vUnit) m :=
  map_thetaCoeff_eq_quasiRCoefficient _ m

end Published3.Links
