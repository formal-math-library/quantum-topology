/-
Integration through a parametrization of the support of a form.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.Integral

/-!
# Integration through a parametrization of the support

`Manifold.integral_eq_setIntegral_of_null`: if, in every chart, the points at which a form of top
degree is nonzero and which a parametrization misses form a null set, the integral of the form is
that of its pull-back by the parametrization.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The sum of the chart integrals of a continuous density of compact support is its integral
through a map which parametrizes almost all of the set where it is nonzero. -/
theorem finsum_chartIntegral_eq_setIntegral_of_null (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : M → F} (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M, μ {y | y ∈ (extChartAt I x).target ∧ D ((extChartAt I x).symm y) ≠ 0 ∧
      (extChartAt I x).symm y ∉ g '' U} = 0) :
    ∑ᶠ i, chartIntegral I μ D (c i) (ρ i) =
      ∫ z in U, |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) ∂μ := by
  classical
  have hfin : {i | (support (ρ i) ∩ tsupport D).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hD
  set S := hfin.toFinset with hS
  have hSmem : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ S := fun i hi => by
    simpa [hS] using hi
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun i hi => by
    by_contra h
    refine hi (chartIntegral_eq_zero I μ D (c i) (ρ i) fun x => ?_)
    by_contra hne
    push Not at hne
    exact h (hSmem i ⟨x, hne.1, subset_tsupport D hne.2⟩)]
  set G : ι → E → F := fun i z =>
    (ρ i (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) • D (g z) with hG
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hmeas := fun i => measurableSet_inter_preimage_source I hU hcont (c i)
  have hvanish : ∀ i, ∀ z ∈ U \ (U ∩ g ⁻¹' (extChartAt I (c i)).source), G i z = 0 := by
    intro i z hz
    have : ρ i (g z) = 0 := by
      by_contra hne
      exact hz.2 ⟨hz.1, hρ i (subset_tsupport _ hne)⟩
    simp only [hG, this, zero_mul, zero_smul]
  have hint : ∀ i, IntegrableOn (G i) U μ := fun i => by
    have h1 := (integrableOn_chart_iff_parametrization I μ (c i) hU hg hinj _).1
      ((integrableOn_chart I μ hD hDc (c i) (ρ i).continuous (hρ i)).mono_set inter_subset_left)
    exact (h1.congr_fun (fun z hz => abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2)
      (hmeas i)).of_forall_sdiff_eq_zero hU (hvanish i)
  have hpiece : ∀ i ∈ S, chartIntegral I μ D (c i) (ρ i) = ∫ z in U, G i z ∂μ := by
    intro i _
    have hcut : chartIntegral I μ D (c i) (ρ i) =
        ∫ y in (extChartAt I (c i)).target ∩ (extChartAt I (c i)).symm ⁻¹' (g '' U),
          (ρ i ((extChartAt I (c i)).symm y) * chartJac I (c i) ((extChartAt I (c i)).symm y)) •
            D ((extChartAt I (c i)).symm y) ∂μ := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_extChartAt_target I (c i)).nullMeasurableSet inter_subset_left ?_
      rw [ae_iff]
      refine measure_mono_null (fun y hy => ?_) (hnull (c i))
      simp only [mem_ofPred_eq, Classical.not_imp] at hy
      refine ⟨hy.1.1, fun h0 => hy.2 (by rw [h0, smul_zero]), fun h => hy.1.2 ⟨hy.1.1, h⟩⟩
    rw [hcut, setIntegral_chart_eq_parametrization I μ (c i) hU hg hinj,
      setIntegral_congr_fun (hmeas i) fun z hz => abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left (hvanish i)).symm
  rw [Finset.sum_congr rfl hpiece, ← integral_finsetSum _ fun i _ => hint i]
  refine setIntegral_congr_fun hU fun z _ => ?_
  show ∑ i ∈ S, (ρ i (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) • D (g z) = _
  by_cases hD0 : D (g z) = 0
  · rw [hD0, smul_zero]
    exact Finset.sum_eq_zero fun i _ => smul_zero _
  have hsum : ∑ i ∈ S, ρ i (g z) = 1 := by
    rw [← ρ.sum_eq_one (mem_univ (g z))]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact hSmem i ⟨g z, hi, subset_tsupport D hD0⟩
  rw [← Finset.sum_smul, ← Finset.sum_mul, hsum, one_mul]

variable [T2Space M]

/-- The integral of a form of top degree which is continuous in charts and of compact support is
the integral of its pull-back by a map parametrizing almost all of the set where it is
nonzero. -/
theorem integral_eq_setIntegral_of_null_of_isCompact [SigmaCompactSpace M] (o : Orientation I M)
    {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0}))
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M, b.addHaar {y | y ∈ (extChartAt I x).target ∧
      α ((extChartAt I x).symm y) ≠ 0 ∧ (extChartAt I x).symm y ∉ g '' U} = 0) :
    integral I o α = ∫ z in U,
      frameSign (o.toFun (g z)) (fun i => mfderiv 𝓘(ℝ, E) I g z (b i)) •
        α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i))) ∂b.addHaar := by
  have h1 : integral I o α = chartSum I o α h (finBasis ℝ E) (finBasis ℝ E).addHaar
      (fun i => ⇑((chartPartition I M).1.toPartitionOfUnity i)) id := by
    rw [integral, dif_pos h]
    rfl
  rw [h1, chartSum_basis I o α h b (finBasis ℝ E), chartSum_eq_finsum_chartIntegral]
  refine (finsum_chartIntegral_eq_setIntegral_of_null I b.addHaar
    (hasCompactSupport_formDensity I o hαc h b) (isContinuousDensity_formDensity I o hα h b)
    _ id (chartPartition_isSubordinate I) hU hg hinj fun x => ?_).trans
    (setIntegral_congr_fun hU fun z _ => ?_)
  · refine measure_mono_null (fun y hy => ?_) (hnull x)
    exact ⟨hy.1, fun h0 => hy.2.1 (formDensity_eq_zero I o α h b h0), hy.2.2⟩
  · exact (frameSign_smul_apply_comp I o α h b (g z)
      ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I g z) : E →ₗ[ℝ] E)).symm

variable [CompactSpace M]

/-- The integral over a compact manifold of a form of top degree which is continuous in charts is
the integral of its pull-back by a map parametrizing almost all of the set where it is
nonzero. -/
theorem integral_eq_setIntegral_of_null (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M, b.addHaar {y | y ∈ (extChartAt I x).target ∧
      α ((extChartAt I x).symm y) ≠ 0 ∧ (extChartAt I x).symm y ∉ g '' U} = 0) :
    integral I o α = ∫ z in U,
      frameSign (o.toFun (g z)) (fun i => mfderiv 𝓘(ℝ, E) I g z (b i)) •
        α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i))) ∂b.addHaar :=
  integral_eq_setIntegral_of_null_of_isCompact I o hα isClosed_closure.isCompact h b hU hg hinj
    hnull

/-- Over a compact manifold the chart sum defining the integral is additive on forms of top degree
which are continuous in charts. -/
theorem integral_add_of_continuousInCharts (o : Orientation I M) {k : ℕ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hβ : ContinuousInCharts I β) (h : k = finrank ℝ E) :
    integral I o (fun x => α x + β x) = integral I o α + integral I o β := by
  unfold integral
  rw [dif_pos h, dif_pos h, dif_pos h]
  exact chartSum_add I o hα isClosed_closure.isCompact hβ isClosed_closure.isCompact h
    (finBasis ℝ E) (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I)

end Manifold
