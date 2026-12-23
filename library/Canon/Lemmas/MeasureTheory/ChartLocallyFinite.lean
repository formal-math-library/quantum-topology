import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Local finiteness of a measure given by densities in charts

A measure on a manifold is often given chart by chart: the image, under each extended chart, of
its restriction to the chart domain is a measure with a density against a fixed measure on the
model space, such as Lebesgue measure. This file shows that the measure is locally finite, hence
finite on compact sets, as soon as each density is bounded near the centre of its chart.

## Main results

* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_map_extChartAt`: a Borel measure whose image
  in the chart at each point `x` has a density, against a locally finite measure, that is bounded
  near the image of `x`, is locally finite.
-/

open MeasureTheory Set Topology
open scoped Manifold

/-- A Borel measure on a manifold is locally finite when, in the chart at each point `x`, the
image of its restriction to the chart domain has a density against a locally finite measure on the
model space that is bounded near the image of `x`. -/
theorem MeasureTheory.Measure.isLocallyFiniteMeasure_of_map_extChartAt {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure M} {ν : Measure E} [IsLocallyFiniteMeasure ν]
    {ρ : M → E → ENNReal}
    (hμ : ∀ x : M, (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
      (ν.restrict (extChartAt I x).target).withDensity (ρ x))
    (hρ : ∀ x : M, ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ᶠ y in 𝓝 (extChartAt I x x), ρ x y ≤ C) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨C, hC, hev⟩ := hρ x
  obtain ⟨V, hxV, hVopen, hνV⟩ := ν.exists_isOpen_measure_lt_top (extChartAt I x x)
  obtain ⟨A, hAsub, hAopen, hxA⟩ := mem_nhds_iff.mp (Filter.inter_mem hev (hVopen.mem_nhds hxV))
  have hS : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  refine ⟨(extChartAt I x) ⁻¹' A ∩ (extChartAt I x).source,
    Filter.inter_mem ((continuousAt_extChartAt x).preimage_mem_nhds (hAopen.mem_nhds hxA))
      (extChartAt_source_mem_nhds x), ?_⟩
  rw [← Measure.restrict_apply' hS, ← Measure.map_apply_of_aemeasurable
    (ContinuousOn.aemeasurable (continuousOn_extChartAt x) hS) hAopen.measurableSet, hμ x,
    withDensity_apply _ hAopen.measurableSet]
  calc ∫⁻ y in A, ρ x y ∂(ν.restrict (extChartAt I x).target)
      ≤ ∫⁻ _ in A, C ∂(ν.restrict (extChartAt I x).target) :=
        setLIntegral_mono measurable_const fun y hy => (hAsub hy).1
    _ = C * (ν.restrict (extChartAt I x).target) A := setLIntegral_const _ _
    _ ≤ C * ν V :=
        mul_le_mul_right ((Measure.restrict_apply_le _ _).trans
          (measure_mono fun y hy => (hAsub hy).2)) C
    _ < ⊤ := ENNReal.mul_lt_top hC.lt_top hνV
