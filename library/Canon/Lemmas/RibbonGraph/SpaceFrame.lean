/-
Frames of space: affine maps of space with a positive determinant preserve its orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.RibbonGraph.SpaceOrientation

/-!
# Frames of space

* `RibbonGraphB.det_spaceBasis`: the determinant of three vectors of space with respect to the
  standard basis is `RibbonGraphB.det3`.
* `RibbonGraphB.preservesAt_space_of_det3_pos`: a map of space whose derivative has a positive
  determinant at a point preserves the orientation of space there.
* `RibbonGraphB.frameMap u v n`: the linear map of space that sends the standard basis to the
  vectors `u`, `v`, `n`; it is injective and preserves the orientation of space when
  `det3 u v n` is positive.
-/

open Set Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonGraphB

/-- The determinant of three vectors of space with respect to the standard basis is `det3`. -/
theorem det_spaceBasis (v : Fin 3 → ℝ × ℝ × ℝ) :
    (Basis.ofEquivFun spaceCoord).det v = det3 (v 0) (v 1) (v 2) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, spaceCoord,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, det3, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The vectors of the standard basis of space. -/
theorem spaceBasis_apply :
    (Basis.ofEquivFun spaceCoord) 0 = (1, 0, 0) ∧
      (Basis.ofEquivFun spaceCoord) 1 = (0, 1, 0) ∧
      (Basis.ofEquivFun spaceCoord) 2 = (0, 0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Basis.coe_ofEquivFun, spaceCoord]

/-- A map of space whose derivative has a positive determinant at a point preserves the
orientation of space there. -/
theorem preservesAt_space_of_det3_pos {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (h : 0 < det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f q := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Basis.ofEquivFun spaceCoord) (Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f q
      ((Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ f q ((Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h' := det_spaceBasis fun i => fderiv ℝ f q ((Basis.ofEquivFun spaceCoord) i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h'
  refine lt_of_lt_of_eq h ?_
  exact h'.symm.trans (congrArg (Basis.ofEquivFun spaceCoord).det hfun.symm)

/-- The linear map of space that sends the vectors `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` to `u`,
`v`, `n`. -/
def frameMap (u v n : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight u +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight v +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight n

theorem frameMap_apply (u v n q : ℝ × ℝ × ℝ) :
    frameMap u v n q = q.1 • u + q.2.1 • v + q.2.2 • n :=
  rfl

/-- The determinant of the images of the standard basis under `RibbonGraphB.frameMap u v n` is
`det3 u v n`. -/
theorem det3_frameMap (u v n : ℝ × ℝ × ℝ) :
    det3 (frameMap u v n (1, 0, 0)) (frameMap u v n (0, 1, 0)) (frameMap u v n (0, 0, 1)) =
      det3 u v n := by
  simp [frameMap_apply]

/-- The affine map `q ↦ p + frameMap u v n q` is injective when `det3 u v n` is positive. -/
theorem injective_add_frameMap (p : ℝ × ℝ × ℝ) {u v n : ℝ × ℝ × ℝ} (h : 0 < det3 u v n) :
    Function.Injective fun q => p + frameMap u v n q := by
  intro q q' hq
  exact injective_of_det3_pos (frameMap u v n) (by rwa [det3_frameMap]) (add_left_cancel hq)

/-- The affine map `q ↦ p + frameMap u v n q` preserves the orientation of space when
`det3 u v n` is positive. -/
theorem preservesAt_add_frameMap (p : ℝ × ℝ × ℝ) {u v n : ℝ × ℝ × ℝ} (h : 0 < det3 u v n)
    (q : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun q => p + frameMap u v n q) q := by
  refine preservesAt_space_of_det3_pos ?_
  have hf : fderiv ℝ (fun q => p + frameMap u v n q) q = frameMap u v n := by
    rw [fderiv_const_add]
    exact (frameMap u v n).fderiv
  rw [hf, det3_frameMap]
  exact h

end RibbonGraphB
