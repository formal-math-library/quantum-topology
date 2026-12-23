/-
The flat brane in ℂ³.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.ConstantForm
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.SkeinCount.NonvanishingField
import Canon.Lemmas.SkeinCount.RayLaw

/-!
# The flat brane

`ℝ³ ⊆ ℂ³` with the field `∂/∂x₃` and the two half-spaces as chain.
-/

noncomputable section

open Set AlgebraicTopology Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- The orientation of the coordinates taken pair by pair is that of the form. -/
theorem isPositiveOrientation : symplectic.IsPositiveOrientation ambient := by
  intro x
  refine ⟨frame, fun i j hij => ?_, rfl⟩
  show form ![frame i, frame j] = _
  rw [frame_apply, frame_apply]
  exact form_frame (i.cast finrank_complex_three) (j.cast finrank_complex_three) hij

/-- The two half-spaces start along the rays. -/
theorem startsAlongRays : StartsAlongRays (⇑real) (IM := 𝓡 3) (fun _ => field) chainMap
    boundaryParam complexStructure :=
  fun m ν hν => exists_inward m ν hν

/-- The flat brane, constant in time. -/
def brane : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  contDiffAt_form := symplectic.contDiffAt_localTwoForm
  ambientOrientation := ambient
  isPositive_ambientOrientation _ := isPositiveOrientation
  map _ := real
  contMDiff_map := real.contMDiff.comp contMDiff_snd
  isClosedEmbedding_map := isClosedEmbedding_track
  isLagrangian _ := isLagrangian
  orientation := Manifold.Orientation.euclidean 3
  metric _ := metric
  contMDiff_metric := metric.contMDiff.comp contMDiff_snd
  vectorField _ _ := field
  contMDiff_vectorField := contMDiff_field
  transverse_vectorField _ _ h := absurd h field_ne_zero
  Chain := Chain
  chainOrientation := chainOrientation
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := chainMap
  contMDiff_chainMap := contMDiff_chainMap.comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap isProperMap_chainMap
  boundaryParam := boundaryParam
  boundaryOrientation := (Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam _ m := chainMap_boundaryParam m
  startsAlongCovectors _ := startsAlongRays.startsAlongCovectors isLagrangian symplectic_dual
  isTransverse _ w hw m h := absurd ⟨m, h.symm⟩ (chainMap_notMem w hw)
  eventually_vectorField_eq_zero _ _ := .of_forall fun w hw m h =>
    absurd ⟨m, h.symm⟩ (chainMap_notMem w hw)
  chainMap_notMem _ w hw := chainMap_notMem w hw
  chainComponent := LocallyConstant.const _ (0 : EuclideanSpace ℝ (Fin 3))
  chainComponent_boundaryParam _ := Subsingleton.elim _ _

end SkeinsOnBranes.Flat
