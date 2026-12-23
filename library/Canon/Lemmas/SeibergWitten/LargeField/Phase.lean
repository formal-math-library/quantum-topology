/-
The complex lines of spinors of a given type.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Quotients of spinors

For unit vectors `v` and `n` the spinors `φ` with `v φ = φ n` are a complex line. So two of them
have a quotient, and a complex number of length one turns one into a real multiple of the other.

## Main definitions

* `SeibergWitten.LargeField.spinorQuotient`: the quotient.

## Main results

* `SeibergWitten.LargeField.spinorSMul_spinorQuotient`: the defining property.
* `SeibergWitten.LargeField.spinorSMul_eq_iff`: the phases that turn a spinor into a direction.
-/

open Quaternion
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten.LargeField

variable {v n : Fin 3 → ℝ} {φ ψ : ℍ[ℝ]}

/-- A quaternion that commutes with a unit vector is in its complex line. -/
theorem eq_of_mul_imQ_comm (hn : n ⬝ᵥ n = 1) {q : ℍ[ℝ]} (h : imQ n * q = q * imQ n) :
    q = (q.re : ℍ[ℝ]) + ⟪imQ n, q⟫ • imQ n := by
  have h0 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 h2 h3
  ext
  · simp [imQ_re]
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.inner_def]
    linear_combination -q.imI * h0 - n 1 * h3 / 2 + n 2 * h2 / 2
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.inner_def]
    linear_combination -q.imJ * h0 - n 2 * h1 / 2 + n 0 * h3 / 2
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.inner_def]
    linear_combination -q.imK * h0 - n 0 * h2 / 2 + n 1 * h1 / 2

/-- The quotient of two spinors in one complex line. -/
def spinorQuotient (n : Fin 3 → ℝ) (φ ψ : ℍ[ℝ]) : ℂ := ⟨⟪φ, ψ⟫, -⟪φ * imQ n, ψ⟫⟩

/-- The spinors of type `α` are a complex line. -/
theorem spinorSMul_spinorQuotient (hn : n ⬝ᵥ n = 1) (hφ : imQ v * φ = φ * imQ n)
    (hψ : imQ v * ψ = ψ * imQ n) (h1 : ‖φ‖ = 1) : spinorSMul n (spinorQuotient n φ ψ) φ = ψ := by
  have h2 : φ * star φ = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1]
    simp
  have h3 : star φ * imQ v = imQ n * star φ := by
    have := congrArg star hφ
    simp only [star_mul] at this
    have h4 (w : Fin 3 → ℝ) : star (imQ w) = -imQ w := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rwa [h4, h4, mul_neg, neg_mul, neg_inj] at this
  have h4 := eq_of_mul_imQ_comm hn (q := star φ * ψ)
    (by rw [← mul_assoc, ← h3, mul_assoc, hψ, mul_assoc])
  have h5 : φ * (star φ * ψ) = ψ := by rw [← mul_assoc, h2, one_mul]
  have h6 : (star φ * ψ).re = ⟪φ, ψ⟫ := by
    simp [Quaternion.inner_def]
  have h7 : ⟪imQ n, star φ * ψ⟫ = ⟪φ * imQ n, ψ⟫ := by
    simp [Quaternion.inner_def]
    ring
  conv_rhs => rw [← h5, h4]
  rw [h6, h7, spinorSMul, spinorQuotient]
  simp

/-- The length of the quotient. -/
theorem norm_spinorQuotient (hn : n ⬝ᵥ n = 1) (hφ : imQ v * φ = φ * imQ n)
    (hψ : imQ v * ψ = ψ * imQ n) (h1 : ‖φ‖ = 1) : ‖spinorQuotient n φ ψ‖ = ‖ψ‖ := by
  have h0 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  conv_rhs => rw [← spinorSMul_spinorQuotient hn hφ hψ h1]
  rw [Cylinder.norm_spinorSMul_eq h0, h1, mul_one]

/-- The numbers that turn a spinor of type `α` into a real multiple of another one. -/
theorem spinorSMul_eq_iff (hn : n ⬝ᵥ n = 1) (hφ : imQ v * φ = φ * imQ n)
    (hψ : imQ v * ψ = ψ * imQ n) (h1 : ‖φ‖ = 1) {c : ℂ} :
    spinorSMul n c ψ = ‖ψ‖ • φ ↔ c * spinorQuotient n φ ψ = ‖ψ‖ := by
  have h0 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have h2 : ‖ψ‖ • φ = spinorSMul n ‖ψ‖ φ := by
    simp [spinorSMul, Quaternion.mul_coe_eq_smul]
  have h3 : spinorSMul n c ψ = spinorSMul n (c * spinorQuotient n φ ψ) φ := by
    conv_lhs => rw [← spinorSMul_spinorQuotient hn hφ hψ h1]
    rw [spinorSMul_spinorSMul h0, mul_comm]
  rw [h3, h2, ← sub_eq_zero, ← Cylinder.spinorSMul_sub_left, ← norm_eq_zero,
    Cylinder.norm_spinorSMul_eq h0, h1, mul_one, norm_eq_zero, sub_eq_zero]

end SeibergWitten.LargeField
