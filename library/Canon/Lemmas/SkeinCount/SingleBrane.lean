/-
Single branes in a family.
-/
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# Single branes

* `SkeinsOnBranes.BraneFamily.single`: a transverse member of a family of branes, as a family
  over a point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily σ IM M)

/-- The brane at `s`, a family over a point, if it is transverse. -/
def single (s : P) (h : B.IsTransverseAt s) : BraneFamily (fun _ : Unit => σ s) IM M where
  __ := B
  contDiffAt_form t x := (B.contDiffAt_form s x).comp (f := fun q : Unit × E => (s, q.2))
    (t, extChartAt 𝓘(ℝ, E) x x) (contDiffAt_const.prodMk contDiffAt_snd)
  isPositive_ambientOrientation _ := B.isPositive_ambientOrientation s
  map _ := B.map s
  contMDiff_map := B.contMDiff_map.comp (contMDiff_const.prodMk contMDiff_snd)
  isClosedEmbedding_map := .prodMap .id <| .of_continuous_injective_isClosedMap
    (B.isLagrangian s).1.isEmbedding.continuous (B.injective_map s)
    (isProperMap_slice B.isClosedEmbedding_map.isProperMap s).isClosedMap
  isLagrangian _ := B.isLagrangian s
  metric _ := B.metric s
  contMDiff_metric := B.contMDiff_metric.comp (contMDiff_const.prodMk contMDiff_snd)
  vectorField _ := B.vectorField s
  contMDiff_vectorField := B.contMDiff_vectorField.comp (contMDiff_const.prodMk contMDiff_snd)
  transverse_vectorField _ := surjective_sumDeriv_field (ξ := fun _ : Unit => B.vectorField s)
    (B.contMDiff_vectorField.comp (contMDiff_const.prodMk contMDiff_snd)) h.1
  chainMap _ := B.chainMap s
  contMDiff_chainMap := B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_snd)
  isProperMap_chainMap := isProperMap_id.prodMap (isProperMap_slice B.isProperMap_chainMap s)
  chainMap_boundaryParam _ := B.chainMap_boundaryParam s
  startsAlongCovectors _ := B.startsAlongCovectors s
  isTransverse _ w hw m hm := surjective_sumDeriv_track
    (f := fun _ : Unit => B.chainMap s) (g := fun _ : Unit => B.map s)
    ((B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_snd)).mdifferentiable (by simp) _)
    ((B.contMDiff_map.comp (contMDiff_const.prodMk contMDiff_snd)).mdifferentiable (by simp) _)
    (h.2 w hw m hm)
  eventually_vectorField_eq_zero _ := B.eventually_vectorField_eq_zero s

end SkeinsOnBranes.BraneFamily
