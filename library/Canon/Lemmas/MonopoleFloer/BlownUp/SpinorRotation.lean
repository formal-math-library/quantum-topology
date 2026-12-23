import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge

/-!
# Multiplication of spinors by `i`

* `MonopoleFloer.spinorSMul_eq`: complex multiplication in terms of multiplication by `i`.
* `MonopoleFloer.spinorSMul_I_I`: multiplication by `i` twice.
* `MonopoleFloer.inner_spinorSMul_I`: multiplication by `i` is skew.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open SeibergWitten (spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Complex multiplication in terms of multiplication by `i`. -/
theorem spinorSMul_eq (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n z ψ = z.re • ψ + z.im • spinorSMul n Complex.I ψ := by
  simp only [spinorSMul, Complex.I_re, Complex.I_im, sub_eq_add_neg, mul_add, mul_neg,
    Quaternion.mul_coe_eq_smul, zero_smul, zero_add, one_smul, smul_neg, mul_smul_comm]

/-- Multiplication by `i` twice. -/
theorem spinorSMul_I_I {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ : ℍ[ℝ]) :
    spinorSMul n Complex.I (spinorSMul n Complex.I ψ) = -ψ := by
  rw [SeibergWitten.spinorSMul_spinorSMul hn, Complex.I_mul_I, spinorSMul_eq]
  simp

/-- Multiplication by `i` is skew. -/
theorem inner_spinorSMul_I {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ φ : ℍ[ℝ]) :
    ⟪spinorSMul n Complex.I ψ, φ⟫ = -⟪ψ, spinorSMul n Complex.I φ⟫ := by
  rw [← inner_spinorSMul hn Complex.norm_I ψ, spinorSMul_I_I hn, inner_neg_right, neg_neg]

end MonopoleFloer
