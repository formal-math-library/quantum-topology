/-
The polar factor of a smooth change of frame.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Canon.Lemmas.Matrix.SmoothSqrt
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation

/-!
# Symmetric positive changes of frame

The square root of `Aᵀ A` of a smooth field `A` of invertible real matrices is a smooth field of
positive definite matrices.  Hence a frame `e'` of the orientation of a frame `e` is a rotation of
a frame whose matrix in `e` is positive definite and symmetric.

## Main results

* `SeibergWitten.exists_contMDiff_polarFactor`: the smooth polar factor.
* `SeibergWitten.exists_posDef_rotated_frame`: the positive frame.
-/

open scoped Manifold ContDiff Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Set Manifold Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The smooth polar factor**: for a smooth field `A` of invertible real matrices there is a
smooth field `P` of positive definite matrices with `P * P = Aᵀ * A`. -/
theorem exists_contMDiff_polarFactor {n : Type} [Fintype n] [DecidableEq n]
    {A : M → Matrix n n ℝ} (hA : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => A x i j)
    (hdet : ∀ x, IsUnit (A x).det) :
    ∃ P : M → Matrix n n ℝ, (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => P x i j) ∧
      ∀ x, (P x).PosDef ∧ P x * P x = (A x)ᵀ * A x := by
  obtain ⟨P, hP, hPG⟩ := Matrix.exists_contMDiffOn_sqrt (s := univ)
    (G := fun x => (A x)ᵀ * A x) (fun i j => ContMDiff.contMDiffOn (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact contMDiff_finsetSum fun m _ => (hA m i).mul (hA m j))) fun x _ => by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.conjTranspose_mul_self (A x)
          (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det (A x)).2 (hdet x)))
  exact ⟨P, fun i j => contMDiffOn_univ.1 (hP i j), fun x => hPG x (mem_univ x)⟩

variable [IsManifold I ∞ M] {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The combinations of a frame with a smooth field of invertible matrices form a frame. -/
theorem isLocalFrameOn_sum_smul (he : IsLocalFrameOn I E ∞ e univ)
    {P : M → Matrix (Fin 3) (Fin 3) ℝ} (hP : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => P x i j)
    (hdet : ∀ x, IsUnit (P x).det) :
    IsLocalFrameOn I E ∞ (fun i x => ∑ j, P x i j • e j x) univ where
  linearIndependent {x} hx := (isLocalFrameOn_matrix_smul he (hdet x)).linearIndependent hx
  generating {x} hx := (isLocalFrameOn_matrix_smul he (hdet x)).generating hx
  contMDiffOn i :=
    ContMDiffOn.sum_section fun j _ => (hP i j).contMDiffOn.smul_section (he.contMDiffOn j)

/-- **A positive frame**: if `e'` has the orientation of `e`, a rotation of `e'` has a symmetric
positive definite matrix in `e`. -/
theorem exists_posDef_rotated_frame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det) :
    ∃ e'' : Fin 3 → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e'' univ ∧
      (∀ x, (frameMatrix he e'' x).PosDef) ∧
      (∀ x, frameMatrix he' e'' x * (frameMatrix he' e'' x)ᵀ = 1) ∧
      ∀ x, (frameMatrix he' e'' x).det = 1 := by
  obtain ⟨P, hP, hPA⟩ := exists_contMDiff_polarFactor (A := fun x => frameMatrix he e' x)
    (fun i j => contMDiff_frameMatrix he he' i j) (fun x => isUnit_det_frameMatrix he he' x)
  have he'' := isLocalFrameOn_sum_smul he hP fun x => (hPA x).1.det_pos.ne'.isUnit
  set e'' : Fin 3 → (x : M) → TangentSpace I x := fun i x => ∑ j, P x i j • e j x
  have hM : ∀ x, frameMatrix he e'' x = P x := fun x =>
    frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl
  have hR : ∀ x, frameMatrix he' e'' x = P x * (frameMatrix he e' x)⁻¹ := by
    intro x
    refine frameMatrix_eq_of_forall_eq_sum_smul he' fun i => ?_
    simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    conv_lhs => rw [← sum_inv_smul_sum_smul e (isUnit_det_frameMatrix he he' x) j x]
    simp only [sum_frameMatrix_smul]
  have horth : ∀ x, frameMatrix he' e'' x * (frameMatrix he' e'' x)ᵀ = 1 := by
    intro x
    have hu := isUnit_det_frameMatrix he he' x
    have hPu : IsUnit (P x).det := (hPA x).1.det_pos.ne'.isUnit
    have hPT : (P x)ᵀ = P x := by simpa using (hPA x).1.isHermitian.eq
    rw [hR, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hPT]
    calc P x * (frameMatrix he e' x)⁻¹ * ((frameMatrix he e' x)ᵀ⁻¹ * P x)
        = P x * ((frameMatrix he e' x)ᵀ * frameMatrix he e' x)⁻¹ * P x := by
          rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = P x * (P x * P x)⁻¹ * P x := by rw [(hPA x).2]
      _ = (P x * (P x)⁻¹) * ((P x)⁻¹ * P x) := by
          rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hPu, Matrix.nonsing_inv_mul _ hPu, Matrix.mul_one]
  refine ⟨e'', he'', fun x => by rw [hM]; exact (hPA x).1, horth, fun x => ?_⟩
  have h1 : (frameMatrix he' e'' x).det * (frameMatrix he' e'' x).det = 1 := by
    have h := congrArg Matrix.det (horth x)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h2 : 0 < (frameMatrix he' e'' x).det := by
    rw [hR, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (hPA x).1.det_pos (inv_pos.2 (hdet x))
  nlinarith

end SeibergWitten
