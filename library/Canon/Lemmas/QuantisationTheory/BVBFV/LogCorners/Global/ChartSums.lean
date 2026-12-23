/-
Integrals of densities integrable in the charts of a covering.
-/
import Canon.Lemmas.Manifold.Integral.ChartChange
import Canon.Manifold.ChartFrame

/-!
# Sums of chart integrals

A density integrable with the weights of a finite family in their charts is integrable in the
charts of the chosen partition of unity, and the two sums of chart integrals agree.

## Main results

* `QuantisationTheory.BVBFV.integrableOn_chart_congr`
* `QuantisationTheory.BVBFV.finsum_chartIntegral_eq_sum`
-/

open MeasureTheory Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : M → F}

/-- Integrability of a weighted density does not depend on the chart. -/
theorem integrableOn_chart_congr {c c' : M} {f : M → ℝ}
    (hf : Function.support f ⊆ (extChartAt I c).source ∩ (extChartAt I c').source)
    (h : IntegrableOn (fun y => (f ((extChartAt I c').symm y) *
      chartJac I c' ((extChartAt I c').symm y)) • D ((extChartAt I c').symm y))
        (extChartAt I c').target μ) :
    IntegrableOn (fun y => (f ((extChartAt I c).symm y) *
      chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
        (extChartAt I c).target μ := by
  set φ := extChartAt I c
  set φ' := extChartAt I c'
  set s : Set E := φ.target ∩ φ.symm ⁻¹' φ'.source
  set s' : Set E := φ'.target ∩ φ'.symm ⁻¹' φ.source
  have hs : MeasurableSet s := measurableSet_extChartAt_target_inter I c c'
  have himg : (φ' ∘ φ.symm) '' s = s' := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      refine ⟨φ'.map_source hy', ?_⟩
      simp only [mem_preimage, Function.comp_apply]
      rw [φ'.left_inv hy']
      exact φ.map_target hy
    · rintro ⟨hz, hz'⟩
      refine ⟨φ (φ'.symm z), ⟨φ.map_source hz', ?_⟩, ?_⟩
      · simp only [mem_preimage]
        rw [φ.left_inv hz']
        exact φ'.map_target hz
      · simp only [Function.comp_apply]
        rw [φ.left_inv hz', φ'.right_inv hz]
  have hinj : InjOn (φ' ∘ φ.symm) s := fun y hy z hz hyz =>
    φ.symm.injOn hy.1 hz.1 (φ'.injOn hy.2 hz.2 hyz)
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt (φ' ∘ φ.symm)
      (tangentCoordChange I c c' (φ.symm y)) s y := fun y hy => by
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := c) (y := c') (z := φ.symm y)
      ⟨φ.map_target hy.1, hy.2⟩
    rw [φ.right_inv hy.1] at h
    exact h.mono (inter_subset_left.trans (extChartAt_target_subset_range (I := I) c))
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hderiv hinj _).1
    ((h.mono_set inter_subset_left).mono_set himg.le)
  have h2 : IntegrableOn (fun y => (f (φ.symm y) * chartJac I c (φ.symm y)) • D (φ.symm y)) s μ :=
    h1.congr_fun (fun y hy => by
      have hx : φ.symm y ∈ φ.source := φ.map_target hy.1
      simp only [Function.comp_apply]
      rw [φ'.left_inv hy.2, chartJac_eq_mul I hx hy.2, smul_smul]
      congr 1
      ring) hs
  refine h2.of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I c) fun y hy => ?_
  have : f (φ.symm y) = 0 := by
    by_contra hne
    exact hy.2 ⟨hy.1, (hf hne).2⟩
  rw [this, zero_mul, zero_smul]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A bounded continuous factor of the weight keeps integrability. -/
theorem integrableOn_chart_mul {c : M} {f g : M → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ x, |g x| ≤ B)
    (h : IntegrableOn (fun y => (f ((extChartAt I c).symm y) *
      chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
        (extChartAt I c).target μ) :
    IntegrableOn (fun y => (g ((extChartAt I c).symm y) * f ((extChartAt I c).symm y) *
      chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
        (extChartAt I c).target μ := by
  simp only [mul_assoc, mul_smul (g _)]
  exact h.bdd_smul B ((hg.comp_continuousOn (continuousOn_extChartAt_symm c)).aestronglyMeasurable
    (measurableSet_extChartAt_target I c)) (ae_of_all _ fun y => hB _)

variable [T2Space M] [CompactSpace M]

/-- **Change of the partition.** -/
theorem finsum_chartIntegral_eq_sum {ι : Type*} [Fintype ι] (φ : ι → M → ℝ) (x : ι → M)
    (hsum : ∀ p, ∑ i, φ i p = 1)
    (hsupp : ∀ i, Function.support (φ i) ⊆ (extChartAt I (x i)).source)
    (hint : ∀ i, IntegrableOn (fun y => (φ i ((extChartAt I (x i)).symm y) *
      chartJac I (x i) ((extChartAt I (x i)).symm y)) • D ((extChartAt I (x i)).symm y))
        (extChartAt I (x i)).target μ) :
    ∑ᶠ c, chartIntegral I μ D c ((chartPartition I M).1 c) =
      ∑ i, chartIntegral I μ D (x i) (φ i) := by
  set ρ := (chartPartition I M).1
  have hρ : ∀ c, Function.support (ρ c) ⊆ (extChartAt I c).source := fun c =>
    (subset_tsupport _).trans (by rw [extChartAt_source]; exact (chartPartition I M).2 c)
  have hfin : {c | (Function.support (ρ c)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hcpt : ∀ c, ∃ B, ∀ p, |ρ c p| ≤ B := fun c =>
    ⟨1, fun p => abs_le.2 ⟨by linarith [ρ.nonneg c p], ρ.le_one c p⟩⟩
  have hpieces : ∀ c i, IntegrableOn (fun y => (ρ c ((extChartAt I (x i)).symm y) *
      φ i ((extChartAt I (x i)).symm y) * chartJac I (x i) ((extChartAt I (x i)).symm y)) •
        D ((extChartAt I (x i)).symm y)) (extChartAt I (x i)).target μ := fun c i =>
    integrableOn_chart_mul (ρ c).contMDiff.continuous (hcpt c).choose_spec (hint i)
  have hsupp2 : ∀ c i, Function.support (fun p => ρ c p * φ i p) ⊆
      (extChartAt I c).source ∩ (extChartAt I (x i)).source := fun c i p hp =>
    ⟨hρ c (left_ne_zero_of_mul hp), hsupp i (right_ne_zero_of_mul hp)⟩
  have hc : ∀ c, chartIntegral I μ D c (ρ c) =
      ∑ i, chartIntegral I μ D (x i) (fun p => ρ c p * φ i p) := fun c => by
    simp only [← chartIntegral_congr_chart I μ D c _ _ (hsupp2 c _)]
    simp only [chartIntegral]
    rw [← integral_finsetSum _ fun i _ => integrableOn_chart_congr
      (hsupp2 c i) (hpieces c i)]
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun y _ => ?_
    simp only [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  have hsub : Function.support (fun c => chartIntegral I μ D c (ρ c)) ⊆ hfin.toFinset := fun c hc' => by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
    by_contra h0
    rw [not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at h0
    exact hc' (by simp [chartIntegral, h0])
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_congr rfl fun c _ => hc c,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chartIntegral]
  rw [← integral_finsetSum _ fun c _ => hpieces c i]
  refine setIntegral_congr_fun (measurableSet_extChartAt_target I (x i)) fun y _ => ?_
  simp only [← Finset.sum_smul, ← Finset.sum_mul]
  congr 2
  have h1 : ∑ c ∈ hfin.toFinset, ρ c ((extChartAt I (x i)).symm y) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ (fun c hc' => ?_)]
    · exact ρ.sum_eq_one (mem_univ _)
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨_, hc'⟩
  rw [h1, one_mul]

end QuantisationTheory.BVBFV

end
