/-
A Borel measure on a Lindelöf manifold is determined by its images in the charts.
-/
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Compactness.Lindelof

/-!
# Measures determined by their images in charts

A measure on a manifold is often given chart by chart: the image, under each extended chart, of
its restriction to the chart domain is prescribed. This file shows that such a prescription
leaves no choice when countably many chart domains cover the manifold, for instance when the
manifold is compact or second countable.

## Main results

* `MeasureTheory.Measure.restrict_source_eq_of_map_eq`: two measures whose restrictions to the
  source of a partial equivalence have the same image have the same restriction.
* `MeasureTheory.Measure.ext_of_map_extChartAt`: two Borel measures on a Lindelöf manifold whose
  restrictions to every chart domain have the same image in the chart are equal.
-/

open MeasureTheory Set Topology

/-- Two measures whose restrictions to the source of a partial equivalence `e` have the same
image under `e` have the same restriction to that source, when `e` is continuous on its
source, its inverse is continuous on its target, and both sets are measurable. -/
theorem MeasureTheory.Measure.restrict_source_eq_of_map_eq {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    (e : PartialEquiv α β) (hs : MeasurableSet e.source) (ht : MeasurableSet e.target)
    (he : ContinuousOn e e.source) (he' : ContinuousOn e.symm e.target) {μ ν : Measure α}
    (h : (μ.restrict e.source).map e = (ν.restrict e.source).map e) :
    μ.restrict e.source = ν.restrict e.source := by
  have key : ∀ (ρ : Measure α) (A : Set α), MeasurableSet A →
      ρ.restrict e.source A = (ρ.restrict e.source).map e (e.symm ⁻¹' A ∩ e.target) := by
    intro ρ A hA
    have hB : MeasurableSet (e.symm ⁻¹' A ∩ e.target) := by
      have h1 : MeasurableSet ((e.target.domRestrict e.symm) ⁻¹' A) :=
        (continuousOn_iff_continuous_domRestrict.1 he').measurable hA
      have h2 := ht.subtype_image h1
      convert h2 using 1
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun hy => ⟨hy.2, hy.1⟩, fun ⟨hy, hy'⟩ => ⟨hy', hy⟩⟩
    rw [Measure.map_apply_of_aemeasurable (ContinuousOn.aemeasurable he hs) hB,
      Measure.restrict_apply' hs, Measure.restrict_apply' hs]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hxA, hx⟩
      exact ⟨⟨by rwa [e.left_inv hx], e.map_source hx⟩, hx⟩
    · rintro ⟨⟨hxA, -⟩, hx⟩
      exact ⟨by rwa [e.left_inv hx] at hxA, hx⟩
  refine Measure.ext fun A hA => ?_
  rw [key μ A hA, key ν A hA, h]

/-- A Borel measure on a Lindelöf manifold is determined by the images, in the charts, of its
restrictions to the chart domains. -/
theorem MeasureTheory.Measure.ext_of_map_extChartAt {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    [LindelofSpace M] {μ ν : Measure M}
    (h : ∀ x : M, (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
      (ν.restrict (extChartAt I x).source).map (extChartAt I x)) : μ = ν := by
  obtain ⟨t, ht, hU⟩ := LindelofSpace.elim_nhds_subcover (fun x : M => (extChartAt I x).source)
    fun x => extChartAt_source_mem_nhds x
  refine (Measure.ext_iff_of_biUnion_eq_univ ht hU).2 fun x _ =>
    Measure.restrict_source_eq_of_map_eq (extChartAt I x) (isOpen_extChartAt_source x).measurableSet
      ?_ (continuousOn_extChartAt x) (continuousOn_extChartAt_symm x) (h x)
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet
