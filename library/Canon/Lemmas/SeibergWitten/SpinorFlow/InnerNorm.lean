/-
The length of a product of spinors.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.UnitSpinors

/-!
# The length of a product of spinors

The product of two spinors in one line has the product of their lengths.
-/

open Complex
open scoped Quaternion

namespace SeibergWitten.SpinorFlow

variable {v n : Fin 3 → ℝ} {a b : ℍ[ℝ]}

/-- The length of the product of two spinors of the line `v a = a n`. -/
theorem norm_spinorInner_eq (hn : n ⬝ᵥ n = 1) (ha : imQ v * a = a * imQ n)
    (hb : imQ v * b = b * imQ n) : ‖spinorInner n a b‖ = ‖a‖ * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [spinorInner, spinorSMul]
    rfl
  have h1 : ‖‖b‖⁻¹ • b‖ = 1 := norm_smul_inv_norm hb0
  have h2 := LargeField.spinorSMul_spinorQuotient hn (φ := ‖b‖⁻¹ • b)
    (by rw [mul_smul_comm, hb, smul_mul_assoc]) ha h1
  set z := LargeField.spinorQuotient n (‖b‖⁻¹ • b) a
  have h3 : spinorSMul n ‖b‖ (‖b‖⁻¹ • b) = b := by
    rw [spinorSMul_eq_sub, ofReal_re, ofReal_im, zero_smul, sub_zero,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hb0)]
  have h4 := spinorInner_spinorSMul_spinorSMul hn h1 z ‖b‖
  have h5 := congrArg re (spinorInner_spinorSMul_spinorSMul hn h1 z z)
  rw [h2, h3] at h4
  rw [h2, mul_conj, ofReal_re, normSq_eq_norm_sq] at h5
  have h6 : (spinorInner n a a).re = ‖a‖ ^ 2 :=
    (Quaternion.inner_def a a).symm.trans (real_inner_self_eq_norm_sq a)
  rw [h4, norm_mul, norm_conj, norm_real, norm_norm,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h6.symm.trans h5)]

/-- The product of spinors is continuous. -/
theorem _root_.Continuous.spinorInner {X : Type*} [TopologicalSpace X] {n : X → Fin 3 → ℝ}
    {a b : X → ℍ[ℝ]} (hn : Continuous n) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => spinorInner (n x) (a x) (b x) := by
  have h1 : Continuous fun x => imQ (n x) := imQCLM.continuous.comp hn
  have h2 : Continuous fun x => spinorSMul (n x) I (b x) :=
    hb.mul (continuous_const.sub (h1.const_smul (1 : ℝ)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Quaternion.continuous_re.comp (ha.mul hb.star)).prodMk
      (Quaternion.continuous_re.comp (ha.mul h2.star)))

end SeibergWitten.SpinorFlow
