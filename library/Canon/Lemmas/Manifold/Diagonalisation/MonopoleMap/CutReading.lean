/-
Cut-off spinors read in charts.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.ChartIntegral
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.DiracInChart

/-!
# Cut-off spinors in charts

The cut-off reading of a smooth positive spinor in a frame, read in the chart, is a smooth function
on `ℝ⁴` supported in a fixed compact subset of the set of coordinates of the frame.

## Main results

* `Manifold.SpincStructureFour.SpinorAtlas.cutReading`, `contDiff_cutReading`,
  `tsupport_cutReading`.
-/

open Bundle Set Function SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SpincStructureFour.SpinorAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

omit [CompactSpace M] in
/-- A component of a spinor field vanishes outside the support of its cut-off. -/
theorem plusField_eq_zero (ψ : S.plusSections) {x : M} {k : Fin 𝔄.count}
    (hx : x ∉ tsupport (𝔄.cut k)) : 𝔄.plusField ψ x k = 0 := by
  rw [plusField_apply, image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- The cut-off reading of a positive spinor in a chart, extended by zero. -/
def cutReading (k : Fin 𝔄.count) (ψ : S.plusSections) : EuclideanSpace ℝ (Fin 4) → Spinor :=
  SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) fun x => 𝔄.plusField ψ x k

omit [CompactSpace M] in
/-- The cut-off reading on the image of the chart. -/
theorem cutReading_apply (k : Fin 𝔄.count) (ψ : S.plusSections)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ (𝔄.chart k).target) :
    𝔄.cutReading k ψ y = 𝔄.plusField ψ ((𝔄.chart k).symm y) k :=
  chartExtend_chartAt (𝔄.center k) _ hy

/-- The compact set carrying the cut-off readings. -/
def cutSupport (k : Fin 𝔄.count) : Set (EuclideanSpace ℝ (Fin 4)) :=
  𝔄.chart k '' tsupport (𝔄.cut k)

/-- The set carrying the cut-off readings is compact. -/
theorem isCompact_cutSupport (k : Fin 𝔄.count) : IsCompact (𝔄.cutSupport k) :=
  isCompact_chart_image _ (isClosed_tsupport _).isCompact
    ((𝔄.tsupport_cut k).trans inter_subset_left)

omit [CompactSpace M] in
/-- The set carrying the cut-off readings lies where chart and frame are defined. -/
theorem cutSupport_subset (k : Fin 𝔄.count) : 𝔄.cutSupport k ⊆ 𝔄.image k :=
  image_subset_iff.2 fun _ hx => 𝔄.mapsTo_chart k (𝔄.tsupport_cut k hx)

/-- The cut-off readings live in the fixed compact set. -/
theorem tsupport_cutReading (k : Fin 𝔄.count) (ψ : S.plusSections) :
    tsupport (𝔄.cutReading k ψ) ⊆ 𝔄.cutSupport k :=
  tsupport_chartExtend _ (isClosed_tsupport _).isCompact
    ((𝔄.tsupport_cut k).trans inter_subset_left) fun _ hx => 𝔄.plusField_eq_zero ψ hx

/-- The cut-off readings are smooth. -/
theorem contDiff_cutReading (k : Fin 𝔄.count) (ψ : S.plusSections) :
    ContDiff ℝ ∞ (𝔄.cutReading k ψ) :=
  contDiff_chartExtend _ (isClosed_tsupport _).isCompact
    ((𝔄.tsupport_cut k).trans inter_subset_left) (fun _ hx => 𝔄.plusField_eq_zero ψ hx)
    (𝔄.contMDiff_cut_smul_plusReading k ψ)

end Manifold.SpincStructureFour.SpinorAtlas
