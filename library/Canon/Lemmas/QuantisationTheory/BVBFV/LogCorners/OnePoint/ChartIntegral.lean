/-
Chart integrals of a density through a parametrization of the set where it is not zero.
-/
import Canon.Lemmas.Manifold.Integral.Parametrization
import Canon.Manifold.ChartFrame

/-!
# Chart integrals through a parametrization

A density on a closed manifold, not necessarily continuous, which vanishes outside the image of
an injective parametrization and whose pull-back is integrable is integrable in every chart
against the partition of unity, and the chart integrals add up to the integral of the pull-back.

## Main results

* `QuantisationTheory.BVBFV.integrableOn_chart_of_parametrization`
* `QuantisationTheory.BVBFV.finsum_chartIntegral_eq_setIntegral_parametrization`
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F} {g : E → M} {U : Set E}

/-- A density vanishing outside a parametrized set with integrable pull-back is integrable in
every chart against the partition of unity. -/
theorem integrableOn_chart_of_parametrization (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hsupp : ∀ x, D x ≠ 0 → x ∈ g '' U)
    (hint : IntegrableOn (fun z => |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z)) U μ)
    (c : M) :
    IntegrableOn (fun y => ((Manifold.chartPartition I M).1 c ((extChartAt I c).symm y) *
        chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
      (extChartAt I c).target μ ∧
    chartIntegral I μ D c ((Manifold.chartPartition I M).1 c) =
      ∫ z in U, (Manifold.chartPartition I M).1 c (g z) •
        |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) ∂μ := by
  set ρ := (Manifold.chartPartition I M).1 c with hρ
  have hsub : tsupport ρ ⊆ (extChartAt I c).source := by
    rw [extChartAt_source]
    exact (Manifold.chartPartition I M).2 c
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hmeas := measurableSet_inter_preimage_source I hU hcont c
  have hG : IntegrableOn (fun z => ρ (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z))
      U μ := by
    refine Integrable.mono hint (((ρ.contMDiff.continuous.comp_continuousOn hcont).aestronglyMeasurable
      hU).smul hint.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((Manifold.chartPartition I M).1.nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((Manifold.chartPartition I M).1.le_one _ _)
  have hcongr : EqOn (fun z => |((tangentCoordChange I (g z) c (g z)).comp
        (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)).det| •
        ((ρ ((extChartAt I c).symm (extChartAt I c (g z))) *
          chartJac I c ((extChartAt I c).symm (extChartAt I c (g z)))) •
            D ((extChartAt I c).symm (extChartAt I c (g z)))))
      (fun z => ρ (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z))
      (U ∩ g ⁻¹' (extChartAt I c).source) := fun z hz => by
    simp only
    rw [abs_det_smul_chart_integrand I D c ρ hz.2, mul_smul]
  have hout : ∀ y ∈ (extChartAt I c).target \
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g '' U)),
      (ρ ((extChartAt I c).symm y) * chartJac I c ((extChartAt I c).symm y)) •
        D ((extChartAt I c).symm y) = 0 := fun y hy => by
    by_contra hne
    exact hy.2 ⟨hy.1, hsupp _ fun h0 => hne (by rw [h0, smul_zero])⟩
  have hvanish : ∀ z ∈ U \ (U ∩ g ⁻¹' (extChartAt I c).source),
      ρ (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hz.2 ⟨hz.1, hsub h⟩, zero_smul]
  refine ⟨(IntegrableOn.of_forall_sdiff_eq_zero ?_
    (measurableSet_extChartAt_target I c) hout), ?_⟩
  · exact (integrableOn_chart_iff_parametrization I μ c hU hg hinj _).2
      ((hG.mono_set inter_subset_left).congr_fun hcongr.symm hmeas)
  · rw [chartIntegral, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_extChartAt_target I c) inter_subset_left hout,
      setIntegral_chart_eq_parametrization I μ c hU hg hinj, setIntegral_congr_fun hmeas hcongr]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left hvanish).symm

/-- **The chart integrals add up to the integral of the pull-back.** -/
theorem finsum_chartIntegral_eq_setIntegral_parametrization (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hsupp : ∀ x, D x ≠ 0 → x ∈ g '' U)
    (hint : IntegrableOn (fun z => |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z)) U μ) :
    ∑ᶠ c, chartIntegral I μ D c ((Manifold.chartPartition I M).1 c) =
      ∫ z in U, |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) ∂μ := by
  set ρ := (Manifold.chartPartition I M).1
  set S := ρ.locallyFinite.finite_nonempty_of_compact.toFinset with hS
  have hmem : ∀ c x, ρ c x ≠ 0 → c ∈ S := fun c x hx => by
    rw [hS, Finite.mem_toFinset]
    exact ⟨x, hx⟩
  have hpiece := fun c => integrableOn_chart_of_parametrization I μ hU hg hinj hsupp hint c
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun c hc => by
    by_contra h
    refine hc ?_
    exact setIntegral_eq_zero_of_forall_eq_zero fun y _ => by
      rw [show ρ c ((extChartAt I c).symm y) = 0 from by_contra fun h' => h (hmem c _ h'),
        zero_mul, zero_smul]]
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  rw [Finset.sum_congr rfl fun c _ => (hpiece c).2, ← integral_finsetSum]
  · refine setIntegral_congr_fun hU fun z _ => ?_
    simp only [← Finset.sum_smul]
    have h : ∑ c ∈ S, ρ c (g z) = 1 := by
      rw [← ρ.sum_eq_one (mem_univ (g z))]
      exact (finsum_eq_sum_of_support_subset _ fun c hc => hmem c _ hc).symm
    rw [h, one_smul]
  · intro c _
    refine Integrable.mono hint (((ρ c).contMDiff.continuous.comp_continuousOn hcont).aestronglyMeasurable
      hU |>.smul hint.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one _ _)

end QuantisationTheory.BVBFV

end
