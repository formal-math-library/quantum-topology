/-
Orthonormal frames for a pair of orthogonal planes in the quaternions.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor

/-!
# Frames for planes in the quaternions

Unit imaginary quaternions `v` and `m` stand for the two orthogonal planes of the vectors `x` with
`v x = x m` and with `v x = - x m`. Traces of bilinear maps can be computed in a frame of vectors in
these planes.

## Main definition

* `SeibergWitten.VortexSurface.IsPlaneFrame`: unit vectors in the two planes.

## Main results

* `SeibergWitten.VortexSurface.exists_isPlaneFrame`: there are frames for the planes.
* `SeibergWitten.VortexSurface.IsPlaneFrame.sum_unit`: traces of bilinear maps.
-/

open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

noncomputable section

namespace SeibergWitten.VortexSurface

variable {v m : Fin 3 → ℝ} {h k : ℍ[ℝ]}

/-- The unit vectors `h` and `k` belong to the planes of the vectors `x` with `v x = x m` and with
`v x = - x m`. -/
structure IsPlaneFrame (v m : Fin 3 → ℝ) (h k : ℍ[ℝ]) : Prop where
  left_unit : v ⬝ᵥ v = 1
  right_unit : m ⬝ᵥ m = 1
  norm_normal : ‖h‖ = 1
  norm_along : ‖k‖ = 1
  mul_normal : imQ v * h = h * imQ m
  mul_along : imQ v * k = -(k * imQ m)

/-- There are frames for the planes. -/
theorem exists_isPlaneFrame (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1) : ∃ h k, IsPlaneFrame v m h k := by
  have h0 {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) : ∃ h : ℍ[ℝ], ‖h‖ = 1 ∧ imQ v * h = h * imQ m := by
    have hv2 := imQ_mul_self_of_unit hv
    have hm2 := imQ_mul_self_of_unit hm
    obtain ⟨k, hk⟩ : ∃ k, unit k - imQ v * unit k * imQ m ≠ 0 := by
      by_contra! h
      have h1 : ∑ k, ⟪unit k, imQ v * unit k * imQ m⟫ = 0 := by
        have h2 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
        simp only [h2, Fin.sum_univ_four, Quaternion.inner_def]
        simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        ring
      have h2 (k : Fin 4) : ⟪unit k, imQ v * unit k * imQ m⟫ = 1 := by
        rw [← sub_eq_zero.1 (h k), inner_unit, if_pos rfl]
      simp [h2] at h1
    set x := unit k - imQ v * unit k * imQ m
    have hx : imQ v * x = x * imQ m := by
      have h1 : imQ v * (imQ v * unit k * imQ m) = -(unit k * imQ m) := by
        rw [← mul_assoc, ← mul_assoc, hv2, neg_one_mul, neg_mul]
      have h2 : imQ v * unit k * imQ m * imQ m = -(imQ v * unit k) := by
        rw [mul_assoc, hm2, mul_neg_one]
      rw [mul_sub, sub_mul, h1, h2]
      abel
    refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hk, ?_⟩
    rw [mul_smul_comm, hx, smul_mul_assoc]
  obtain ⟨h, hh, hh'⟩ := h0 hm
  obtain ⟨k, hk, hk'⟩ := h0 (m := -m) (by simpa using hm)
  refine ⟨h, k, hv, hm, hh, hk, hh', hk'.trans ?_⟩
  rw [← mul_neg]
  exact congrArg (k * ·) (map_neg imQCLM m)

namespace IsPlaneFrame

variable (hf : IsPlaneFrame v m h k)

include hf

/-- The planes are complex lines. -/
theorem imQ_mul_imQ_mul (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := by
  rw [← mul_assoc, imQ_mul_self_of_unit hf.left_unit, neg_one_mul]

/-- Multiplication by the unit quaternion is an isometry. -/
theorem norm_imQ_mul (x : ℍ[ℝ]) : ‖imQ v * x‖ = ‖x‖ := by
  rw [norm_mul, norm_imQ hf.left_unit, one_mul]

/-- The complex lines of the two vectors have an orthonormal frame. -/
theorem orthonormal : Orthonormal ℝ ![h, imQ v * h, k, imQ v * k] := by
  have h0 (x : ℍ[ℝ]) : ⟪x, imQ v * x⟫ = 0 := by
    linarith [inner_imQ_mul v x x, real_inner_comm x (imQ v * x)]
  have h1 : ⟪h, imQ v * k⟫ = 0 := by
    have h2 := inner_imQ_mul v h k
    have h3 := inner_mul_imQ m h k
    rw [hf.mul_normal] at h2
    rw [h2, hf.mul_along, inner_neg_right] at h3
    rw [hf.mul_along, inner_neg_right]
    linarith
  have h2 : ⟪h, k⟫ = 0 := by
    have h3 := inner_imQ_mul v h (imQ v * k)
    have h4 := inner_mul_imQ m h (k * imQ m)
    rw [hf.imQ_mul_imQ_mul, inner_neg_right, neg_neg, hf.mul_normal, hf.mul_along,
      inner_neg_right] at h3
    rw [mul_assoc, imQ_mul_self_of_unit hf.right_unit, mul_neg_one, inner_neg_right, neg_neg] at h4
    linarith
  have h3 : ⟪imQ v * h, k⟫ = 0 := by rw [inner_imQ_mul, h1, neg_zero]
  have h4 : ⟪imQ v * h, imQ v * k⟫ = 0 := by
    rw [inner_imQ_mul, hf.imQ_mul_imQ_mul, inner_neg_right, h2, neg_zero, neg_zero]
  simp [orthonormal_vecCons_iff, Fin.forall_fin_succ, hf.norm_normal, hf.norm_along,
    hf.norm_imQ_mul, h0, h1, h2, h3, h4]

/-- **The trace of a bilinear map** in the frame. -/
theorem sum_unit {X : Type*} [AddCommGroup X] [Module ℝ X] (B : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] X) :
    ∑ i, B (unit i) (unit i) =
      B h h + B (imQ v * h) (imQ v * h) + B k k + B (imQ v * k) (imQ v * k) := by
  have h1 := InnerProductSpace.canonicalCovariantTensor_eq_sum ℍ[ℝ] unitBasis
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum ℍ[ℝ] (OrthonormalBasis.mk hf.orthonormal
    (hf.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [Quaternion.finrank_eq_four])).ge)] at h1
  simpa [Fin.sum_univ_four] using (congrArg (TensorProduct.lift B) h1).symm

end IsPlaneFrame

end SeibergWitten.VortexSurface
