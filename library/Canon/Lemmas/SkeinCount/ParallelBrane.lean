/-
Two parallel copies of ℝ³ in ℂ³ as a brane with two components.
-/
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.ParallelModel

/-!
# A brane with two components

`ℝ³` and `ℝ³ + (i, 0, 0)`, each with the field `∂/∂x₃` and two half-spaces as chain.

## Main definitions

* `SkeinsOnBranes.Flat.parallel`: the brane.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- **Two parallel copies of `ℝ³`** as one brane, constant in time. -/
def parallel : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) where
  contDiffAt_form := symplectic.contDiffAt_localTwoForm
  ambientOrientation := ambient
  isPositive_ambientOrientation _ := isPositiveOrientation
  map _ := twoReal
  contMDiff_map := contMDiff_twoReal.comp contMDiff_snd
  isClosedEmbedding_map := IsClosedEmbedding.id.prodMap isClosedEmbedding_twoReal
  isLagrangian _ := isLagrangian_twoReal
  orientation := (Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)
  metric _ := exists_twoMetric.choose
  contMDiff_metric := exists_twoMetric.choose.contMDiff.comp contMDiff_snd
  vectorField _ _ := field
  contMDiff_vectorField := contMDiff_twoField.comp contMDiff_snd
  transverse_vectorField _ _ h := absurd h field_ne_zero
  Chain := Chain ⊕ Chain
  chainOrientation := chainOrientation.sum chainOrientation
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := Sum.elim (twoHalf 1) (twoHalf (-1))
  contMDiff_chainMap := ((contMDiff_twoHalf 1).sumElim (contMDiff_twoHalf (-1))).comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap
    (isProperMap_sumElim (isProperMap_twoHalf one_ne_zero) (isProperMap_twoHalf (by norm_num)))
  boundaryParam := Sum.map boundaryParam boundaryParam
  boundaryOrientation :=
    ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)).sum
      ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3))
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam.sumMap contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam.sumMap isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam := by rintro _ (m | m) <;> exact twoHalf_boundaryParam _ m
  startsAlongCovectors _ m ν hν := (exists_covector_twoReal m ν hν).imp fun r h => ⟨h.1, fun w =>
    (h.2 w).trans (congrArg _ (exists_twoMetric.choose_spec _ field w).symm)⟩
  isTransverse _ w hw m h := absurd (mem_range_parallel h) hw
  eventually_vectorField_eq_zero _ _ := .of_forall fun w hw m h =>
    absurd (mem_range_parallel h) hw
  chainMap_notMem _ w hw := fun ⟨m, h⟩ => hw (mem_range_parallel h.symm)
  chainComponent := chainCopy
  chainComponent_boundaryParam := by
    rintro ((x | x) | (x | x))
    exacts [copy_isLeft (.inl x), copy_isLeft (.inr x), copy_isLeft (.inl x), copy_isLeft (.inr x)]

end SkeinsOnBranes.Flat
