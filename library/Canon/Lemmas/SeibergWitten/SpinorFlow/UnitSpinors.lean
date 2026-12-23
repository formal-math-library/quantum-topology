/-
Unit spinors.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries

/-!
# Unit spinors

The two lines of spinors of a direction hold unit spinors, and these give coordinates.
-/

open Quaternion
open scoped RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {v n : Fin 3 → ℝ} {φ ψ b : ℍ[ℝ]}

theorem spinorInner_eq_spinorQuotient (n : Fin 3 → ℝ) (φ ψ : ℍ[ℝ]) :
    spinorInner n ψ φ = LargeField.spinorQuotient n φ ψ := by
  apply Complex.ext
  · simp [spinorInner, LargeField.spinorQuotient, Quaternion.inner_def]
    ring
  · simp [spinorInner, LargeField.spinorQuotient, Quaternion.inner_def, spinorSMul]
    ring

theorem spinorSMul_eq_sub (n : Fin 3 → ℝ) (z : ℂ) (φ : ℍ[ℝ]) :
    spinorSMul n z φ = z.re • φ - z.im • (φ * imQ n) := by
  rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]

/-- The product of two multiples of a unit spinor. -/
theorem spinorInner_spinorSMul_spinorSMul (hn : n ⬝ᵥ n = 1) (h1 : ‖φ‖ = 1) (z w : ℂ) :
    spinorInner n (spinorSMul n z φ) (spinorSMul n w φ) = z * (starRingEnd ℂ) w := by
  have h2 : ⟪φ, φ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h3 : ⟪φ * imQ n, φ⟫ = 0 := by
    have h := LargeField.inner_mul_imQ n φ φ
    rw [real_inner_comm (φ * imQ n) φ] at h
    linarith
  have h4 : ⟪φ * imQ n, φ * imQ n⟫ = 1 := by
    rw [LargeField.inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn]
    simp [h1]
  have h5 : φ * imQ n * imQ n = -φ := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  rw [spinorInner_eq_spinorQuotient, LargeField.spinorQuotient]
  apply Complex.ext
  · simp only [spinorSMul_eq_sub, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h2, h3, h4, real_inner_comm (φ * imQ n) φ]
    simp
  · simp only [spinorSMul_eq_sub, sub_mul, smul_mul_assoc, h5, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, inner_neg_left, h2, h3, h4,
      real_inner_comm (φ * imQ n) φ]
    simp
    ring

/-- There are unit spinors in the line `v φ = φ n`. -/
theorem exists_unit_spinor (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ∃ φ : ℍ[ℝ], ‖φ‖ = 1 ∧ imQ v * φ = φ * imQ n := by
  by_contra! h
  have h1 (φ : ℍ[ℝ]) : imQ v * φ * imQ n = φ := by
    by_contra hφ
    have h2 : LargeField.alphaPart v n φ ≠ 0 := fun h0 => hφ <| by
      rw [LargeField.alphaPart, smul_eq_zero, sub_eq_zero] at h0
      exact (h0.resolve_left (by norm_num)).symm
    refine h (‖LargeField.alphaPart v n φ‖⁻¹ • LargeField.alphaPart v n φ)
      (norm_smul_inv_norm h2) ?_
    rw [mul_smul_comm, smul_mul_assoc, LargeField.imQ_mul_alphaPart hv hn]
  have h2 (φ : ℍ[ℝ]) : imQ v * φ = φ * imQ v := by
    have h3 := congrArg (φ * ·) (h1 1)
    simp only [mul_one, ← mul_assoc] at h3
    have h4 := congrArg (· * imQ n) ((h1 φ).trans h3.symm)
    simpa [mul_assoc, imQ_mul_self_of_dotProduct_self hn] using h4
  have h3 := h2 (imQ ![1, 0, 0])
  have h4 := h2 (imQ ![0, 1, 0])
  have h5 := congrArg QuaternionAlgebra.imJ h3
  have h6 := congrArg QuaternionAlgebra.imK h3
  have h7 := congrArg QuaternionAlgebra.imK h4
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h5 h6 h7
  have h8 : v 0 = 0 := by linarith
  have h9 : v 1 = 0 := by linarith
  have h10 : v 2 = 0 := by linarith
  simp [dotProduct, Fin.sum_univ_three, h8, h9, h10] at hv

/-- There are unit spinors in the line `v ψ = -ψ n`. -/
theorem exists_unit_spinor_neg (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ∃ ψ : ℍ[ℝ], ‖ψ‖ = 1 ∧ imQ v * ψ = -(ψ * imQ n) := by
  obtain ⟨ψ, hψ, h⟩ := exists_unit_spinor (v := -v) (by rwa [neg_dotProduct_neg]) hn
  refine ⟨ψ, hψ, ?_⟩
  rw [← h, show imQ (-v) = -imQ v from map_neg imQCLM v, neg_mul, neg_neg]

/-- Spinors of different lines are orthogonal. -/
theorem inner_eq_zero_of_lines (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hφ : imQ v * φ = φ * imQ n) (hψ : imQ v * ψ = -(ψ * imQ n)) : ⟪φ, ψ⟫ = 0 := by
  have h1 : ⟪imQ v * φ, imQ v * ψ⟫ = ⟪φ, ψ⟫ := by
    rw [LargeField.inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv]
    simp
  have h2 : ⟪φ * imQ n, ψ * imQ n⟫ = ⟪φ, ψ⟫ := by
    rw [LargeField.inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn]
    simp
  rw [hφ, hψ, inner_neg_right, h2] at h1
  linarith

/-- The product with the spinor `φ`. -/
def spinorForm (φ : ℍ[ℝ]) (n : Fin 3 → ℝ) : ℍ[ℝ] →L[ℝ] ℂ :=
  (innerSL ℝ φ).smulRight (1 : ℂ) - (innerSL ℝ (φ * imQ n)).smulRight Complex.I

theorem spinorForm_apply (φ χ : ℍ[ℝ]) (n : Fin 3 → ℝ) :
    spinorForm φ n χ = spinorInner n χ φ := by
  rw [spinorInner_eq_spinorQuotient, LargeField.spinorQuotient]
  apply Complex.ext <;> simp [spinorForm]

/-- A spinor of the line `v χ = -χ n` as a multiple of a unit spinor. -/
theorem spinorSMul_spinorInner_self (hn : n ⬝ᵥ n = 1) (hψ : imQ v * ψ = -(ψ * imQ n))
    (h1 : ‖ψ‖ = 1) (hb : imQ v * b = -(b * imQ n)) : spinorSMul n (spinorInner n b ψ) ψ = b := by
  have h2 : imQ (-v) = -imQ v := map_neg imQCLM v
  rw [spinorInner_eq_spinorQuotient]
  refine LargeField.spinorSMul_spinorQuotient (v := -v) hn ?_ ?_ h1
  · rw [h2, neg_mul, hψ, neg_neg]
  · rw [h2, neg_mul, hb, neg_neg]

end SeibergWitten.SpinorFlow
