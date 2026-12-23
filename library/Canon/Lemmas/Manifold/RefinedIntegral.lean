/-
Integrals of densities over refined preferred charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.Sections
import Canon.Lemmas.Manifold.RefinedCharts

/-!
# Integrals over refined charts

Restricting the preferred charts of a closed manifold to chosen neighbourhoods does not change the
integral of a continuous density.

## Main results

* `Manifold.Refined.chartIntegral_eq`: one chart integral.
* `Manifold.Refined.sum_chartIntegral`: the integral over the manifold.
* `DiracSystem.SectionCharts.sectionInner_eq_of_innerDensity`: inner products of sections.
-/

open MeasureTheory Set Function DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.Refined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : ∀ x : M, TopologicalSpace.OpenNhdsOf x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A weight supported in the domain of a refined chart gives the same integral in that chart as
in the whole one. -/
theorem chartIntegral_eq (μ : Measure E) (D : M → F) (c : Refined H M U) (f : Refined H M U → ℝ)
    (hf : support f ⊆ (extChartAt I c).source) :
    chartIntegral I μ (fun x => D (toBase x)) c f =
      chartIntegral I μ D (toBase c) (fun x => f (toBase.symm x)) := by
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target I (toBase c)) (extChartAt_target_subset c) fun y hy => ?_).symm
  have h : f (toBase.symm ((extChartAt I (toBase c)).symm y)) = 0 := by
    by_contra hne
    refine hy.2 ?_
    have h2 := (extChartAt I c).map_source (hf hne)
    rwa [extChartAt_apply, Homeomorph.apply_symm_apply, (extChartAt I (toBase c)).right_inv hy.1]
      at h2
  rw [show f ((extChartAt I c).symm y) = 0 from h, zero_mul, zero_smul]

variable [T2Space M] [CompactSpace M]

/-- **Refining the charts does not change the integral of a continuous density.** -/
theorem sum_chartIntegral (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F}
    (hD : IsContinuousDensity I D) :
    ∑ c ∈ chartIndex I (Refined H M U),
        chartIntegral I μ (fun x => D (toBase x)) c ((chartPartition I (Refined H M U)).1 c) =
      ∑ c ∈ chartIndex I M, chartIntegral I μ D c ((chartPartition I M).1 c) := by
  classical
  set P := (chartPartition I (Refined H M U)).1.toPartitionOfUnity
  set Q := (chartPartition I M).1.toPartitionOfUnity
  let P' : PartitionOfUnity (Refined H M U) M := P
  have hP : P'.IsSubordinate fun c => (extChartAt I (toBase c)).source := fun c x hx =>
    ((extChartAt_source c).subset (tsupport_chartPartition c hx)).1
  have h := finsum_chartIntegral_eq I μ (HasCompactSupport.of_compactSpace D) hD P' toBase hP Q id
    fun c => tsupport_chartPartition c
  rw [finsum_eq_sum_of_support_subset (s := chartIndex I (Refined H M U)) _ fun c hc =>
      by
        by_contra h0
        exact hc (chartIntegral_eq_zero I μ D _ _ fun x =>
          .inl (chartPartition_eq_zero h0 (toBase.symm x))),
    finsum_eq_sum_of_support_subset (s := chartIndex I M) _ fun c hc => by
        by_contra h0
        exact hc (chartIntegral_eq_zero I μ D _ _ fun x =>
          .inl (chartPartition_eq_zero h0 x))] at h
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h
  exact chartIntegral_eq μ D c _ fun x hx =>
    tsupport_chartPartition c (subset_tsupport _ hx)

end Manifold.Refined

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {U : ∀ x : M, TopologicalSpace.OpenNhdsOf x}
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {W' : Manifold.Refined H M U → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

/-- A bundle over refined charts has the inner product of two sections of a bundle over the charts
when it has their integrand. -/
theorem sectionInner_eq_of_innerDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    (Y : SectionCharts I (Manifold.Refined H M U) W' F') (X : SectionCharts I M W F)
    (p q : ∀ x, W' x) (P Q : X.sections)
    (h : ∀ x, Y.innerDensity p q x = X.innerDensity P.1 Q.1 (Manifold.Refined.toBase x)) :
    Y.sectionInner μ p q = X.sectionInner μ P.1 Q.1 := by
  rw [sectionInner, sectionInner, show Y.innerDensity p q = _ from funext h]
  exact Manifold.Refined.sum_chartIntegral μ (X.isContinuousDensity_innerDensity P Q)

end DiracSystem.SectionCharts

end
