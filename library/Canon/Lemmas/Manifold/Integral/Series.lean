/-
Series of chart integrals of integrable densities on a manifold.
-/
import Canon.Lemmas.Manifold.Integral.Partition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Series of chart integrals over a partition of unity

For a density which is integrable, that is, whose weighted chart integrals of the norm form a
convergent series, the series over a partition of unity subordinate to chart domains of the
integrals in these charts converges and does not depend on the partition of unity
(`Manifold.tsum_chartIntegral_eq`).  No compactness of the support is needed.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- An integral is the sum of the integrals with countably many nonnegative weights of sum one. -/
theorem hasSum_integral_smul_of_sum_eq_one {α F ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Countable ι] {w : ι → α → ℝ} {g : α → F}
    (hw : ∀ i, AEStronglyMeasurable (w i) μ) (h0 : ∀ i a, 0 ≤ w i a)
    (h1 : ∀ᵐ a ∂μ, HasSum (fun i => w i a) 1) (hg : Integrable g μ) :
    HasSum (fun i => ∫ a, w i a • g a ∂μ) (∫ a, g a ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun i a => w i a * ‖g a‖)
    (fun i => (hw i).smul hg.1) (fun i => Filter.Eventually.of_forall fun a => ?_) ?_ ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 i a)]
  · filter_upwards [h1] with a ha using ha.summable.mul_right _
  · refine hg.norm.congr ?_
    filter_upwards [h1] with a ha
    rw [tsum_mul_right, ha.tsum_eq, one_mul]
  · filter_upwards [h1] with a ha
    simpa using ha.smul_const (g a)

/-- The functions of a partition of unity that are not zero form a countable family on a
`σ`-compact space. -/
theorem countable_support_partition {ι M : Type*} [TopologicalSpace M] [SigmaCompactSpace M]
    (ρ : PartitionOfUnity ι M) : {i | (support (ρ i)).Nonempty}.Countable := by
  have h : LocallyFinite fun i : {i | (support (ρ i)).Nonempty} => support (ρ i.1) :=
    ρ.locallyFinite.comp_injective Subtype.val_injective
  exact countable_coe_iff.1 (countable_univ_iff.1 (h.countable_univ fun i => i.2))

/-- The values of a partition of unity at a point sum to one. -/
theorem hasSum_partition {ι M : Type*} [TopologicalSpace M] (ρ : PartitionOfUnity ι M) (x : M) :
    HasSum (fun i => ρ i x) 1 := by
  have hfin : (support fun i => ρ i x).Finite := ρ.locallyFinite.point_finite x
  have h : HasSum (fun i => ρ i x) (∑ i ∈ hfin.toFinset, ρ i x) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simpa using hi
  rwa [← finsum_eq_sum _ hfin, ρ.sum_eq_one (mem_univ x)] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A density is integrable for the weight `f` in the chart at `c`. -/
def IntegrableWeighted (μ : Measure E) (D : M → F) (c : M) (f : M → ℝ) : Prop :=
  IntegrableOn (fun y => (f ((extChartAt I c).symm y) * chartJac I c ((extChartAt I c).symm y)) •
    D ((extChartAt I c).symm y)) (extChartAt I c).target μ

omit [FiniteDimensional ℝ E] in
/-- In one chart, a weighted integral is the sum of its parts along a partition of unity. -/
theorem hasSum_chartIntegral_mul [SigmaCompactSpace M] (μ : Measure E) (D : M → F) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : M) (f : M → ℝ) (hint : IntegrableWeighted I μ D c f) :
    HasSum (fun i => chartIntegral I μ D c fun x => f x * ρ i x) (chartIntegral I μ D c f) := by
  set t : Set ι := {i | (support (ρ i)).Nonempty}
  have : Countable t := (countable_support_partition ρ).to_subtype
  have hsupp : support (fun i => chartIntegral I μ D c fun x => f x * ρ i x) ⊆ t := fun i hi => by
    by_contra hne
    refine hi (chartIntegral_eq_zero I μ D c _ fun x => Or.inl ?_)
    have : ρ i x = 0 := by
      by_contra hx
      exact hne ⟨x, hx⟩
    simp [this]
  rw [← hasSum_subtype_iff_of_support_subset hsupp]
  have hz : ∀ x, HasSum (fun i : t => ρ i.1 x) 1 := fun x =>
    (hasSum_subtype_iff_of_support_subset
      (show (support fun i => ρ i x) ⊆ t from fun i hi => ⟨x, hi⟩)).2 (hasSum_partition ρ x)
  have key := hasSum_integral_smul_of_sum_eq_one
    (μ := μ.restrict (extChartAt I c).target)
    (w := fun (i : t) y => ρ i.1 ((extChartAt I c).symm y))
    (fun i => ((ρ i.1).continuous.comp_continuousOn
      (continuousOn_extChartAt_symm (I := I) c)).aestronglyMeasurable
        (measurableSet_extChartAt_target I c))
    (fun i y => ρ.nonneg i.1 _) (Filter.Eventually.of_forall fun y => hz _) hint
  refine key.congr_fun fun i => ?_
  unfold chartIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The density of the norms is integrable where the density is, for a nonnegative weight. -/
theorem IntegrableWeighted.norm {μ : Measure E} {D : M → F} {c : M} {f : M → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : IntegrableWeighted I μ D c f) : IntegrableWeighted I μ (fun x => ‖D x‖) c f := by
  refine (Integrable.norm h).congr (Filter.Eventually.of_forall fun y => ?_)
  show ‖_ • _‖ = _ * ‖_‖
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hf _) (show 0 ≤ chartJac I c _ from abs_nonneg _))]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The norm of a weighted chart integral is at most that of the norms. -/
theorem norm_chartIntegral_le (μ : Measure E) (D : M → F) (c : M) {f : M → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ‖chartIntegral I μ D c f‖ ≤ chartIntegral I μ (fun x => ‖D x‖) c f := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  show ‖_ • _‖ = _ * ‖_‖
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hf _) (show 0 ≤ chartJac I c _ from abs_nonneg _))]

/-- **Independence of the partition of unity.**  For a density `D`, integrable in the charts of
two partitions of unity, whose chart integrals of the norm along the first one form a convergent
series, the series of the chart integrals of `D` along the two partitions have the same sum. -/
theorem tsum_chartIntegral_eq [SigmaCompactSpace M] [CompleteSpace F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {D : M → F} {ι ι' : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    (ρ' : PartitionOfUnity ι' M) (c' : ι' → M)
    (hρ' : ρ'.IsSubordinate fun j => (extChartAt I (c' j)).source)
    (hint : ∀ i, IntegrableWeighted I μ D (c i) (ρ i))
    (hint' : ∀ j, IntegrableWeighted I μ D (c' j) (ρ' j))
    (hsum : Summable fun i => chartIntegral I μ (fun x => ‖D x‖) (c i) (ρ i)) :
    ∑' i, chartIntegral I μ D (c i) (ρ i) = ∑' j, chartIntegral I μ D (c' j) (ρ' j) := by
  have hnn : ∀ i j x, 0 ≤ ρ i x * ρ' j x := fun i j x =>
    mul_nonneg (ρ.nonneg i x) (ρ'.nonneg j x)
  obtain ⟨N, hNdef⟩ : ∃ N : ι → ι' → ℝ, ∀ i j, N i j =
      chartIntegral I μ (fun x => ‖D x‖) (c i) fun x => ρ i x * ρ' j x := ⟨_, fun _ _ => rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ι → ι' → F, ∀ i j, a i j =
      chartIntegral I μ D (c i) fun x => ρ i x * ρ' j x := ⟨_, fun _ _ => rfl⟩
  have hle : ∀ i j, ‖a i j‖ ≤ N i j := fun i j => by
    rw [hNdef, hadef]
    exact norm_chartIntegral_le I μ D _ (hnn i j)
  have hNrow : ∀ i, HasSum (N i) (chartIntegral I μ (fun x => ‖D x‖) (c i) (ρ i)) := fun i => by
    rw [funext (hNdef i)]
    exact hasSum_chartIntegral_mul I μ _ ρ' (c i) _ ((hint i).norm I (ρ.nonneg i))
  have hN : Summable (uncurry N) :=
    (summable_prod_of_nonneg fun p => (norm_nonneg _).trans (hle p.1 p.2)).2
      ⟨fun i => (hNrow i).summable, hsum.congr fun i => (hNrow i).tsum_eq.symm⟩
  have ha : Summable (uncurry a) := .of_norm_bounded hN fun p => hle p.1 p.2
  have hrow : ∀ i, HasSum (a i) (chartIntegral I μ D (c i) (ρ i)) := fun i => by
    rw [funext (hadef i)]
    exact hasSum_chartIntegral_mul I μ D ρ' (c i) _ (hint i)
  have hcol : ∀ j, HasSum (fun i => a i j) (chartIntegral I μ D (c' j) (ρ' j)) := fun j => by
    refine (hasSum_chartIntegral_mul I μ D ρ (c' j) _ (hint' j)).congr_fun fun i => ?_
    rw [hadef, chartIntegral_congr_chart I μ D (c i) (c' j) _ fun x hx => ⟨hρ i (subset_tsupport _
        (left_ne_zero_of_mul hx)), hρ' j (subset_tsupport _ (right_ne_zero_of_mul hx))⟩]
    congr 1
    funext x
    exact mul_comm _ _
  have h1 := ha.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ι' ι).hasSum_iff.2 ha.hasSum).prod_fiberwise hcol
  exact h1.tsum_eq.trans h2.tsum_eq.symm

end Manifold
