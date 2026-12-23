/-
Independence of the partition of unity for integrals of densities on a manifold.
-/
import Canon.Lemmas.Manifold.Integral.ChartChange
import Mathlib.Topology.PartitionOfUnity

/-!
# Sums of chart integrals over a partition of unity

For a continuous density of compact support, the sum over a partition of unity subordinate to
chart domains of the integrals in these charts does not depend on the partition of unity
(`Manifold.finsum_chartIntegral_eq`).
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

/-- A density `D` is continuous when, in every preferred chart, its coefficient
`chartJac I c x • D x` is a continuous function of `x` on the domain of the chart. -/
def IsContinuousDensity (D : M → F) : Prop :=
  ∀ c : M, ContinuousOn (fun x => chartJac I c x • D x) (extChartAt I c).source

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A chart integral vanishes when the weight vanishes wherever the density does not. -/
theorem chartIntegral_eq_zero [MeasurableSpace E] (μ : Measure E) (D : M → F) (c : M) (f : M → ℝ)
    (h : ∀ x, f x = 0 ∨ D x = 0) : chartIntegral I μ D c f = 0 := by
  unfold chartIntegral
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  rcases h ((extChartAt I c).symm y) with h0 | h0
  · rw [h0, zero_mul, zero_smul]
  · rw [h0, smul_zero]

omit [FiniteDimensional ℝ E] in
/-- In a chart, a continuous density of compact support weighted by a continuous function whose
support lies in the domain of the chart is integrable. -/
theorem integrableOn_chart (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {D : M → F}
    (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) (c : M) {g : M → ℝ}
    (hg : Continuous g) (hgc : tsupport g ⊆ (extChartAt I c).source) :
    IntegrableOn (fun y => (g ((extChartAt I c).symm y) *
      chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
      (extChartAt I c).target μ := by
  set φ := extChartAt I c with hφ
  have hK : IsCompact (tsupport g ∩ tsupport D) := hD.inter_left (isClosed_tsupport g)
  have hKc : IsCompact (φ '' (tsupport g ∩ tsupport D)) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) c).mono
      (inter_subset_left.trans hgc))
  have hcont : ContinuousOn (fun y => (g (φ.symm y) * chartJac I c (φ.symm y)) • D (φ.symm y))
      φ.target := by
    have h1 : ContinuousOn (fun y => g (φ.symm y)) φ.target :=
      hg.comp_continuousOn (continuousOn_extChartAt_symm (I := I) c)
    have h2 : ContinuousOn (fun y => chartJac I c (φ.symm y) • D (φ.symm y)) φ.target :=
      (hDc c).comp (continuousOn_extChartAt_symm (I := I) c) φ.mapsTo_symm
    refine (h1.smul h2).congr fun y _ => ?_
    exact mul_smul _ _ _
  have hsub : φ '' (tsupport g ∩ tsupport D) ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hgc hx.1)
  refine (hcont.mono hsub).integrableOn_compact hKc |>.of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target I c) fun y hy => ?_
  by_cases hg0 : g (φ.symm y) = 0
  · rw [hg0, zero_mul, zero_smul]
  by_cases hD0 : D (φ.symm y) = 0
  · rw [hD0, smul_zero]
  exfalso
  refine hy.2 ⟨φ.symm y, ⟨subset_tsupport g hg0, subset_tsupport D hD0⟩, φ.right_inv hy.1⟩

omit [FiniteDimensional ℝ E] in
/-- Splitting a chart integral along a partition of unity: only the finitely many functions of
the partition whose support meets the support of the density contribute. -/
theorem chartIntegral_eq_sum_mul (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {D : M → F}
    (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (S : Finset ι)
    (hS : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ S) (c : M) {f : M → ℝ}
    (hf : Continuous f) (hfc : tsupport f ⊆ (extChartAt I c).source) :
    chartIntegral I μ D c f = ∑ i ∈ S, chartIntegral I μ D c (fun x => f x * ρ i x) := by
  unfold chartIntegral
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    set x := (extChartAt I c).symm y
    show (f x * chartJac I c x) • D x = ∑ i ∈ S, (f x * ρ i x * chartJac I c x) • D x
    by_cases hD0 : D x = 0
    · rw [hD0, smul_zero]
      exact (Finset.sum_eq_zero fun i _ => smul_zero _).symm
    have hsum : ∑ i ∈ S, ρ i x = 1 := by
      rw [← ρ.sum_eq_one (mem_univ x)]
      refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
      exact hS i ⟨x, hi, subset_tsupport D hD0⟩
    rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  · intro i _
    have hfi : Continuous fun x => f x * ρ i x := hf.mul (ρ i).continuous
    have hsupp : tsupport (fun x => f x * ρ i x) ⊆ (extChartAt I c).source :=
      (tsupport_mul_subset_left (f := f) (g := fun x => ρ i x)).trans hfc
    exact integrableOn_chart I μ hD hDc c hfi hsupp

/-- **Independence of the partition of unity.**  For a continuous density `D` of compact
support, the sum over a partition of unity subordinate to chart domains of the integrals of `D`
in these charts is the same for any two such partitions of unity. -/
theorem finsum_chartIntegral_eq (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F}
    (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι ι' : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    (ρ' : PartitionOfUnity ι' M) (c' : ι' → M)
    (hρ' : ρ'.IsSubordinate fun j => (extChartAt I (c' j)).source) :
    ∑ᶠ i, chartIntegral I μ D (c i) (ρ i) = ∑ᶠ j, chartIntegral I μ D (c' j) (ρ' j) := by
  classical
  have hfin : {i | (support (ρ i) ∩ tsupport D).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hD
  have hfin' : {j | (support (ρ' j) ∩ tsupport D).Nonempty}.Finite :=
    ρ'.locallyFinite.finite_nonempty_inter_compact hD
  set S := hfin.toFinset with hS
  set S' := hfin'.toFinset with hS'
  have hSmem : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ S := fun i hi => by
    simpa [hS] using hi
  have hSmem' : ∀ j, (support (ρ' j) ∩ tsupport D).Nonempty → j ∈ S' := fun j hj => by
    simpa [hS'] using hj
  have hzero : ∀ i, i ∉ S → chartIntegral I μ D (c i) (ρ i) = 0 := fun i hi => by
    refine chartIntegral_eq_zero I μ D (c i) (ρ i) fun x => ?_
    by_contra hne
    push Not at hne
    exact hi (hSmem i ⟨x, hne.1, subset_tsupport D hne.2⟩)
  have hzero' : ∀ j, j ∉ S' → chartIntegral I μ D (c' j) (ρ' j) = 0 := fun j hj => by
    refine chartIntegral_eq_zero I μ D (c' j) (ρ' j) fun x => ?_
    by_contra hne
    push Not at hne
    exact hj (hSmem' j ⟨x, hne.1, subset_tsupport D hne.2⟩)
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun i hi => by
      by_contra h; exact hi (hzero i h),
    finsum_eq_sum_of_support_subset (s := S') _ fun j hj => by
      by_contra h; exact hj (hzero' j h)]
  have h1 : ∀ i ∈ S, chartIntegral I μ D (c i) (ρ i) =
      ∑ j ∈ S', chartIntegral I μ D (c' j) (fun x => ρ i x * ρ' j x) := fun i _ => by
    rw [chartIntegral_eq_sum_mul I μ hD hDc ρ' S' hSmem' (c i) (ρ i).continuous (hρ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine chartIntegral_congr_chart I μ D (c i) (c' j) _ fun x hx => ?_
    have hx' : ρ i x * ρ' j x ≠ 0 := hx
    exact ⟨hρ i (subset_tsupport _ (left_ne_zero_of_mul hx')),
      hρ' j (subset_tsupport _ (right_ne_zero_of_mul hx'))⟩
  have h2 : ∀ j ∈ S', chartIntegral I μ D (c' j) (ρ' j) =
      ∑ i ∈ S, chartIntegral I μ D (c' j) (fun x => ρ i x * ρ' j x) := fun j _ => by
    rw [chartIntegral_eq_sum_mul I μ hD hDc ρ S hSmem (c' j) (ρ' j).continuous (hρ' j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext x
    exact mul_comm _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

end Manifold
