/-
The flat brane in a symplectic manifold with a two-sphere.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.ConstantForm
import Canon.Lemmas.SkeinCount.HoledSpace
import Canon.Lemmas.SkeinCount.NonvanishingField
import Canon.Lemmas.SkeinCount.RayLaw

/-!
# The flat brane beside a sphere

`ℝ³ ⊆ ℂ³` is a brane also in the complement of the points of imaginary part `(1, 0, 0)`, which has
a two-sphere.
-/

noncomputable section

open scoped Manifold ContDiff

namespace SkeinsOnBranes.Holed

open Flat

/-- The two half-spaces start along the rays. -/
theorem startsAlongRays : StartsAlongRays real (IM := 𝓡 3) (fun _ => field) chainMap boundaryParam
    (openStructure space) :=
  fun m ν hν => exists_inward m ν hν

/-- The flat brane, constant in time. -/
def brane : RadialBraneFamily (fun _ : ℝ => openForm space) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  contDiffAt_form := (openForm space).contDiffAt_localTwoForm
  ambientOrientation := ambient.restrictOpens space
  isPositive_ambientOrientation _ x := by
    refine ⟨frame, fun i j hij => ?_, rfl⟩
    show form ![frame i, frame j] = _
    rw [frame_apply, frame_apply]
    exact form_frame (i.cast finrank_complex_three) (j.cast finrank_complex_three) hij
  map _ := real
  contMDiff_map := contMDiff_real.comp contMDiff_snd
  isClosedEmbedding_map := Topology.IsClosedEmbedding.id.prodMap isClosedEmbedding_real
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

end SkeinsOnBranes.Holed
