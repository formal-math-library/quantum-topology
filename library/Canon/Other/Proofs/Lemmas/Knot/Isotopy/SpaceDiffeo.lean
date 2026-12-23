import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Orientation-preserving diffeomorphisms between open sets of space

Such maps carry knots and surfaces that lie in their source to knots and surfaces, and so serve
for changes of coordinates, like inversions, that are not defined on all of space.
-/

noncomputable section

open scoped ContDiff
open Set

namespace Canon

/-- An orientation-preserving diffeomorphism from one open subset of space onto another. -/
structure SpaceDiffeo where
  /-- The underlying partial homeomorphism. -/
  toPartialHomeo : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  smooth : ContDiffOn ℝ ∞ toPartialHomeo toPartialHomeo.source
  smooth_symm : ContDiffOn ℝ ∞ toPartialHomeo.symm toPartialHomeo.target
  det_pos : ∀ x ∈ toPartialHomeo.source, 0 < (fderiv ℝ toPartialHomeo x).det

namespace SpaceDiffeo

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable (φ : SpaceDiffeo)

/-- At a point of the source the derivative of the inverse is a left inverse of the derivative. -/
lemma fderiv_symm_comp {x : Space} (hx : x ∈ φ.toPartialHomeo.source) :
    (fderiv ℝ φ.toPartialHomeo.symm (φ.toPartialHomeo x)).comp (fderiv ℝ φ.toPartialHomeo x) =
      ContinuousLinearMap.id ℝ Space := by
  have h1 := ((φ.smooth_symm.contDiffAt (φ.toPartialHomeo.open_target.mem_nhds
      (φ.toPartialHomeo.map_source hx))).differentiableAt (by simp)).hasFDerivAt.comp x
    ((φ.smooth.contDiffAt (φ.toPartialHomeo.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  refine h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq ?_)
  filter_upwards [φ.toPartialHomeo.open_source.mem_nhds hx] with y hy
  exact φ.toPartialHomeo.left_inv hy

/-- The derivative of the inverse keeps the orientation. -/
lemma det_fderiv_symm_pos {y : Space} (hy : y ∈ φ.toPartialHomeo.target) :
    0 < (fderiv ℝ φ.toPartialHomeo.symm y).det := by
  have h := congrArg ContinuousLinearMap.det
    (φ.fderiv_symm_comp (φ.toPartialHomeo.map_target hy))
  rw [φ.toPartialHomeo.right_inv hy] at h
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at h
  exact pos_of_mul_pos_left (h ▸ one_pos) (φ.det_pos _ (φ.toPartialHomeo.map_target hy)).le

/-- The end of an ambient isotopy as a diffeomorphism of space. -/
def ofIsotopy (ψ : AmbientIsotopy) : SpaceDiffeo where
  toPartialHomeo := (Homeomorph.mk ⟨ψ.toFun 1, ψ.invFun 1, ψ.left_inv 1, ψ.right_inv 1⟩
    (ψ.smooth_at 1).continuous (ψ.smooth_inv_at 1).continuous).toOpenPartialHomeomorph
  smooth := (ψ.smooth_at 1).contDiffOn
  smooth_symm := (ψ.smooth_inv_at 1).contDiffOn
  det_pos x _ := ψ.det_fderiv_pos 1 x

@[simp] lemma ofIsotopy_apply (ψ : AmbientIsotopy) (x : Space) :
    (ofIsotopy ψ).toPartialHomeo x = ψ.toFun 1 x := rfl

@[simp] lemma ofIsotopy_symm_apply (ψ : AmbientIsotopy) (x : Space) :
    (ofIsotopy ψ).toPartialHomeo.symm x = ψ.invFun 1 x := rfl

@[simp] lemma ofIsotopy_source (ψ : AmbientIsotopy) :
    (ofIsotopy ψ).toPartialHomeo.source = univ := rfl

/-- The composite of two diffeomorphisms, on the points where it makes sense. -/
def trans (ψ : SpaceDiffeo) : SpaceDiffeo where
  toPartialHomeo := φ.toPartialHomeo.trans ψ.toPartialHomeo
  smooth := ψ.smooth.comp (φ.smooth.mono fun x hx => hx.1) fun x hx => hx.2
  smooth_symm := φ.smooth_symm.comp (ψ.smooth_symm.mono fun x hx => hx.1) fun x hx => hx.2
  det_pos x hx := by
    have h1 := ((φ.smooth.contDiffAt (φ.toPartialHomeo.open_source.mem_nhds hx.1)).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((ψ.smooth.contDiffAt (ψ.toPartialHomeo.open_source.mem_nhds hx.2)).differentiableAt
      (by simp)).hasFDerivAt
    have h : HasFDerivAt (φ.toPartialHomeo.trans ψ.toPartialHomeo) _ x := h2.comp x h1
    rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    exact mul_pos (ψ.det_pos _ hx.2) (φ.det_pos _ hx.1)

end SpaceDiffeo

end Canon
