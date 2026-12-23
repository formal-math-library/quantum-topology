/-
The parts of a spinor in a flat frame.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePairing
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFrame

/-!
# The parts of a spinor in a flat frame

In a flat frame with the orthogonal unit vectors `v` and `m` and the unit spinor `w`, the spinors
`w` and `-m w` are an orthonormal basis over the complex numbers. So a spinor consists of two parts,
its products with these.

## Main results

* `SeibergWitten.VortexSurface.IsFlatFrame.spinorInner_imQ_mul`: the parts after a multiplication by
  `v` or `m`.
* `SeibergWitten.VortexSurface.IsFlatFrame.spinorInner_eq_add`: products of spinors.
-/

open Complex FurtherProofs.MonopoleKnot SeibergWitten.SpinorFlow
open scoped ComplexConjugate Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]}

private theorem spinorInner_imQ_mul (a : Fin 3 → ℝ) (ψ q : ℍ[ℝ]) :
    spinorInner n (imQ a * ψ) q = -spinorInner n ψ (imQ a * q) := by
  apply Complex.ext <;>
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

private theorem spinorInner_neg_right (ψ q : ℍ[ℝ]) :
    spinorInner n ψ (-q) = -spinorInner n ψ q := by
  apply Complex.ext <;> simp [spinorInner, spinorSMul]

/-- The unit vector `n` acts as the imaginary unit, up to the sign. -/
theorem spinorInner_mul_imQ (hn : n ⬝ᵥ n = 1) (ψ q : ℍ[ℝ]) :
    spinorInner n (ψ * imQ n) q = -(I * spinorInner n ψ q) ∧
      spinorInner n ψ (q * imQ n) = I * spinorInner n ψ q := by
  have h1 (ψ : ℍ[ℝ]) : ψ * imQ n * imQ n = -ψ := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  have h2 := LargeField.inner_mul_imQ n q (ψ * imQ n)
  have h3 := LargeField.inner_mul_imQ n q ψ
  rw [h1, inner_neg_right, neg_neg] at h2
  simp only [← spinorForm_apply]
  refine ⟨?_, ?_⟩
  · apply Complex.ext <;> simp [spinorForm, h2, h3]
  · apply Complex.ext <;> simp [spinorForm, h1]

private theorem spinorInner_spinorSMul (hn : n ⬝ᵥ n = 1) (z : ℂ) (ψ q : ℍ[ℝ]) :
    spinorInner n ψ (spinorSMul n z q) = conj z * spinorInner n ψ q := by
  have h1 : spinorSMul n z q = z.re • q + (-z.im) • (q * imQ n) := by
    rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm, neg_smul, sub_eq_add_neg]
  have h2 : conj z = z.re - z.im * I := by apply Complex.ext <;> simp
  rw [h1, spinorInner_add_right, spinorInner_smul_right, spinorInner_smul_right,
    (spinorInner_mul_imQ hn ψ q).2, h2, ofReal_neg]
  ring

namespace IsFlatFrame

variable (hw : IsFlatFrame v n 1 (imQ m) w)
include hw

/-- **The parts of a spinor** after a multiplication by one of the vectors of the frame. -/
theorem spinorInner_imQ_mul (ψ : ℍ[ℝ]) :
    spinorInner n (imQ v * ψ) w = -(I * spinorInner n ψ w) ∧
    spinorInner n (imQ v * ψ) (-(imQ m * w)) = I * spinorInner n ψ (-(imQ m * w)) ∧
    spinorInner n (imQ m * ψ) w = spinorInner n ψ (-(imQ m * w)) ∧
    spinorInner n (imQ m * ψ) (-(imQ m * w)) = -spinorInner n ψ w := by
  obtain ⟨-, -, h1, h2, -⟩ := hw.rules
  simp only [star_one, mul_one] at h1 h2
  simp only [VortexSurface.spinorInner_imQ_mul, spinorInner_neg_right, mul_neg, neg_neg, h1, h2,
    hw.imQ_mul, ← mul_assoc (imQ m), spinorInner_mul_imQ hw.spinorDirection, true_and]

/-- The spinor in terms of its parts. -/
private theorem spinorSMul_add (ψ : ℍ[ℝ]) : spinorSMul n (spinorInner n ψ w) w +
    spinorSMul n (spinorInner n ψ (-(imQ m * w))) (-(imQ m * w)) = ψ := by
  obtain ⟨-, -, -, h2, -⟩ := hw.rules
  simp only [star_one, mul_one] at h2
  rw [spinorSMul_spinorInner_eq_alphaPart hw.direction hw.spinorDirection hw.imQ_mul hw.norm_spinor,
    spinorSMul_spinorInner_eq_betaPart hw.direction hw.spinorDirection,
    LargeField.alphaPart_add_betaPart]
  · rw [mul_neg, h2, neg_neg, hw.imQ_mul, neg_mul, neg_neg, mul_assoc]
  · rw [norm_neg, norm_mul, hw.norm_normal, hw.norm_spinor, one_mul]

/-- **Products of spinors** in terms of the parts. -/
theorem spinorInner_eq_add (φ ψ : ℍ[ℝ]) : spinorInner n φ ψ =
    conj (spinorInner n ψ w) * spinorInner n φ w + conj (spinorInner n ψ (-(imQ m * w))) *
      spinorInner n φ (-(imQ m * w)) := by
  conv_lhs => rw [← hw.spinorSMul_add ψ]
  rw [spinorInner_add_right, spinorInner_spinorSMul hw.spinorDirection,
    spinorInner_spinorSMul hw.spinorDirection]

/-- The length of a spinor in terms of the parts. -/
theorem norm_sq_eq_add (ψ : ℍ[ℝ]) :
    ‖ψ‖ ^ 2 = ‖spinorInner n ψ w‖ ^ 2 + ‖spinorInner n ψ (-(imQ m * w))‖ ^ 2 := by
  have h1 := congrArg re (hw.spinorInner_eq_add ψ ψ)
  rw [conj_mul', conj_mul'] at h1
  rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
  exact h1.trans (by norm_cast)

end IsFlatFrame

end SeibergWitten.VortexSurface
