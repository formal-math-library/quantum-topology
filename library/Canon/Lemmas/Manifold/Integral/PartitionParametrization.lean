/-
Integrals of densities through finitely many parametrizations.
-/
import Canon.Lemmas.Manifold.Integral.Parametrization

/-!
# Integrals of densities through finitely many parametrizations

The chart integrals of a continuous density of compact support add up to the sum of the integrals
of finitely many weighted pull-backs, when the weights are continuous functions with sum one
where the density is not zero and each is supported in the image of its injective parametrization.

## Main results

* `Manifold.finsum_chartIntegral_eq_sum_setIntegral_of_support`.
* `Manifold.finsum_chartIntegral_eq_sum_setIntegral`: weights with sum one everywhere.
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

/-- **Integration through finitely many parametrizations.**  Weights `f i` with sum one where the
density is not zero, supported in the images `g i '' U i`, split the integral of a continuous
density `D` of compact support. -/
theorem finsum_chartIntegral_eq_sum_setIntegral_of_support (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F}
    (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    {κ : Type*} [Fintype κ] {f : κ → M → ℝ} (hf : ∀ j, Continuous (f j))
    (hf1 : ∀ x, D x ≠ 0 → ∑ j, f j x = 1) {g : κ → E → M} {U : κ → Set E}
    (hU : ∀ j, MeasurableSet (U j))
    (hg : ∀ j, ∀ z ∈ U j, MDifferentiableAt 𝓘(ℝ, E) I (g j) z) (hinj : ∀ j, InjOn (g j) (U j))
    (hfg : ∀ j x, f j x ≠ 0 → x ∈ g j '' U j) :
    ∑ᶠ i, chartIntegral I μ D (c i) (ρ i) =
      ∑ j, ∫ z in U j, (f j (g j z) * |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det|) •
        D (g j z) ∂μ := by
  classical
  have hfin : {i | (support (ρ i) ∩ tsupport D).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hD
  set S := hfin.toFinset with hS
  have hSmem : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ S := fun i hi => by
    simpa [hS] using hi
  have hzero : ∀ i, i ∉ S → chartIntegral I μ D (c i) (ρ i) = 0 := fun i hi => by
    refine chartIntegral_eq_zero I μ D (c i) (ρ i) fun x => ?_
    by_contra hne
    push Not at hne
    exact hi (hSmem i ⟨x, hne.1, subset_tsupport D hne.2⟩)
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun i hi => by
      by_contra h; exact hi (hzero i h)]
  -- the pull-back by `g j` of the part of index `i`, `j`
  set G : ι → κ → E → F := fun i j z =>
    (ρ i (g j z) * f j (g j z) * |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det|) • D (g j z)
    with hG
  have hcont : ∀ j, ContinuousOn (g j) (U j) := fun j z hz =>
    (hg j z hz).continuousAt.continuousWithinAt
  have hsrc : ∀ i j, tsupport (fun x => ρ i x * f j x) ⊆ (extChartAt I (c i)).source := fun i j =>
    (tsupport_mul_subset_left (f := fun x => ρ i x) (g := f j)).trans (hρ i)
  have hvanish : ∀ i j, ∀ z ∈ U j \ (U j ∩ g j ⁻¹' (extChartAt I (c i)).source), G i j z = 0 := by
    intro i j z hz
    have : ρ i (g j z) = 0 := by
      by_contra hne
      exact hz.2 ⟨hz.1, hρ i (subset_tsupport _ hne)⟩
    simp only [hG, this, zero_mul, zero_smul]
  have hchart := fun i j => integrableOn_chart I μ hD hDc (c i)
    (g := fun x => ρ i x * f j x) ((ρ i).continuous.mul (hf j)) (hsrc i j)
  have hint : ∀ i j, IntegrableOn (G i j) (U j) μ := by
    intro i j
    have h2 := (integrableOn_chart_iff_parametrization I μ (c i) (hU j) (hg j) (hinj j) _).1
      ((hchart i j).mono_set inter_subset_left)
    refine IntegrableOn.of_forall_sdiff_eq_zero ?_ (hU j) (hvanish i j)
    refine h2.congr_fun (fun z hz => ?_)
      (measurableSet_inter_preimage_source I (hU j) (hcont j) (c i))
    exact abs_det_smul_chart_integrand I D (c i) (fun x => ρ i x * f j x) hz.2
  have hsplit : ∀ i, chartIntegral I μ D (c i) (ρ i) =
      ∑ j, chartIntegral I μ D (c i) (fun x => ρ i x * f j x) := fun i => by
    unfold chartIntegral
    rw [← integral_finsetSum _ fun j _ => hchart i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum]
    by_cases hy : D ((extChartAt I (c i)).symm y) = 0
    · rw [hy, smul_zero, smul_zero]
    · rw [hf1 _ hy, mul_one]
  have hpiece : ∀ i j, chartIntegral I μ D (c i) (fun x => ρ i x * f j x) =
      ∫ z in U j, G i j z ∂μ := by
    intro i j
    unfold chartIntegral
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I (c i))
      (inter_subset_left (t := (extChartAt I (c i)).symm ⁻¹' (g j '' U j))) fun y hy => by
        have : f j ((extChartAt I (c i)).symm y) = 0 := by
          by_contra hne
          exact hy.2 ⟨hy.1, hfg j _ hne⟩
        simp only [this, mul_zero, zero_mul, zero_smul],
      setIntegral_chart_eq_parametrization I μ (c i) (hU j) (hg j) (hinj j),
      setIntegral_congr_fun (measurableSet_inter_preimage_source I (hU j) (hcont j) (c i))
        fun z hz => abs_det_smul_chart_integrand I D (c i) (fun x => ρ i x * f j x) hz.2]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU j) inter_subset_left
      (hvanish i j)).symm
  simp only [hsplit, hpiece]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_finsetSum _ fun i _ => hint i j]
  refine setIntegral_congr_fun (hU j) fun z _ => ?_
  simp only [hG]
  by_cases hD0 : D (g j z) = 0
  · rw [hD0, smul_zero]
    exact Finset.sum_eq_zero fun i _ => smul_zero _
  have hsum : ∑ i ∈ S, ρ i (g j z) = 1 := by
    rw [← ρ.sum_eq_one (mem_univ (g j z))]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact hSmem i ⟨g j z, hi, subset_tsupport D hD0⟩
  rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul]

/-- **Integration through finitely many parametrizations**, for weights with sum one
everywhere. -/
theorem finsum_chartIntegral_eq_sum_setIntegral (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F}
    (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    {κ : Type*} [Fintype κ] {f : κ → M → ℝ} (hf : ∀ j, Continuous (f j))
    (hf1 : ∀ x, ∑ j, f j x = 1) {g : κ → E → M} {U : κ → Set E}
    (hU : ∀ j, MeasurableSet (U j))
    (hg : ∀ j, ∀ z ∈ U j, MDifferentiableAt 𝓘(ℝ, E) I (g j) z) (hinj : ∀ j, InjOn (g j) (U j))
    (hfg : ∀ j x, f j x ≠ 0 → x ∈ g j '' U j) :
    ∑ᶠ i, chartIntegral I μ D (c i) (ρ i) =
      ∑ j, ∫ z in U j, (f j (g j z) * |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det|) •
        D (g j z) ∂μ :=
  finsum_chartIntegral_eq_sum_setIntegral_of_support I μ hD hDc ρ c hρ hf (fun x _ => hf1 x)
    hU hg hinj hfg

end Manifold
