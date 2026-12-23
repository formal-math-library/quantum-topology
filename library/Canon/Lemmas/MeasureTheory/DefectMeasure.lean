/-
Identification of weak limits of densities that converge locally uniformly off finitely many
points.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Defect measures

Let finite measures `μs n = fn n ν` on a compact metric space tend weakly to `μ`, with continuous
densities `fn n` that tend to `f` locally uniformly off a finite set `S` that is null for `ν`.
Then `μ` is `f ν` plus point masses at the points of `S`: the mass `μ {s}` is what the densities
lose in the limit at `s`.  In bubbling arguments this identifies the limit of the energy
densities.

## Main results

* `MeasureTheory.FiniteMeasure.integrable_of_tendsto_locallyUniformlyOn`: `f` is integrable.
* `MeasureTheory.FiniteMeasure.eq_withDensity_add_sum_dirac`: the limit measure.
* `MeasureTheory.FiniteMeasure.tendsto_integral_mul_of_locallyUniformlyOn`: the same against test
  functions.
* `MeasureTheory.FiniteMeasure.tendsto_integral_mul_sub`: the mass at a point as a limit.
-/

open Filter Metric Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] {fn : ℕ → X → ℝ} {f : X → ℝ} {S : Finset X}
  {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The limit density is continuous off the finite set. -/
theorem continuousOn_limit (hfn : ∀ n, Continuous (fn n))
    (hlim : TendstoLocallyUniformlyOn fn f atTop (S : Set X)ᶜ) : ContinuousOn f (S : Set X)ᶜ :=
  hlim.continuousOn (Eventually.of_forall fun n => (hfn n).continuousOn).frequently

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The limit of nonnegative densities is nonnegative off the finite set. -/
theorem limit_nonneg (hfn₀ : ∀ n x, 0 ≤ fn n x)
    (hlim : TendstoLocallyUniformlyOn fn f atTop (S : Set X)ᶜ) {x : X} (hx : x ∉ S) : 0 ≤ f x :=
  ge_of_tendsto' (hlim.tendsto_at (Finset.mem_coe.not.2 hx)) fun n => hfn₀ n x

omit [CompactSpace X] [IsFiniteMeasure ν] in
/-- The limit density is almost everywhere measurable. -/
theorem aemeasurable_limit (hS : ∀ s ∈ S, ν {s} = 0) (hfn : ∀ n, Continuous (fn n))
    (hlim : TendstoLocallyUniformlyOn fn f atTop (S : Set X)ᶜ) : AEMeasurable f ν := by
  have hnull : ν (S : Set X) = 0 := by
    rw [← sum_measure_singleton]
    exact Finset.sum_eq_zero hS
  have h := (continuousOn_limit hfn hlim).aemeasurable (μ := ν)
    S.measurableSet.compl
  rwa [Measure.restrict_eq_self_of_ae_mem] at h
  rw [ae_iff]
  simpa using hnull

variable (hfn : ∀ n, Continuous (fn n)) (hfn₀ : ∀ n x, 0 ≤ fn n x)
  (hμs : ∀ n, (μs n : Measure X) = ν.withDensity fun x => ENNReal.ofReal (fn n x))
  (hμ : Tendsto μs atTop (𝓝 μ))
  (hlim : TendstoLocallyUniformlyOn fn f atTop (S : Set X)ᶜ)

omit [CompactSpace X] [IsFiniteMeasure ν] in
include hfn hfn₀ hμs in
/-- The integral against a density. -/
theorem integral_eq_integral_mul (g : X → ℝ) (n : ℕ) :
    ∫ x, g x ∂(μs n : Measure X) = ∫ x, g x * fn n x ∂ν := by
  rw [hμs n]
  calc ∫ x, g x ∂ν.withDensity (fun x => ((fn n x).toNNReal : ℝ≥0∞)) =
        ∫ x, (fn n x).toNNReal • g x ∂ν :=
        integral_withDensity_eq_integral_smul (hfn n).measurable.real_toNNReal g
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (hfn₀ n x), mul_comm])

omit [CompactSpace X] in
include hfn hfn₀ hμs hμ hlim in
/-- Test functions supported off the finite set do not see the defect. -/
theorem integral_eq_integral_mul_of_support (g : X →ᵇ ℝ) {K : Set X} (hK : IsCompact K)
    (hKS : K ⊆ (S : Set X)ᶜ) (hg : ∀ x ∉ K, g x = 0) :
    ∫ x, g x ∂(μ : Measure X) = ∫ x, g x * f x ∂ν := by
  have h1 : Tendsto (fun n => ∫ x, g x * fn n x ∂ν) atTop (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
    simp only [← integral_eq_integral_mul hfn hfn₀ hμs]
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) g
  refine tendsto_nhds_unique h1 ?_
  have hu : TendstoUniformlyOn fn f atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hlim.mono hKS)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((continuousOn_limit hfn hlim).mono hKS)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖ * (|C| + 1)) ?_ ?_
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact Eventually.of_forall fun n => (g.continuous.mul (hfn n)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · rw [norm_mul]
      refine mul_le_mul (g.norm_coe_le_norm x) ?_ (norm_nonneg _) (norm_nonneg _)
      have h2 := hn x hx
      rw [dist_comm, dist_eq_norm] at h2
      linarith [norm_le_insert' (fn n x) (f x), hC x hx, le_abs_self C]
    · rw [hg x hx, zero_mul, norm_zero]
      positivity
  · by_cases hx : x ∈ K
    · exact tendsto_const_nhds.mul (hu.tendsto_at hx)
    · simp [hg x hx]

include hfn hfn₀ hμs hμ hlim in
/-- On compact sets off the finite set the limit measure has the limit density. -/
theorem apply_eq_withDensity_of_isCompact {K : Set X} (hK : IsCompact K)
    (hKS : K ⊆ (S : Set X)ᶜ) :
    (μ : Measure X) K = ν.withDensity (fun x => ENNReal.ofReal (f x)) K := by
  obtain ⟨δ, hδ, hδS⟩ := hK.exists_cthickening_subset_open S.finite_toSet.isClosed.isOpen_compl hKS
  set δs : ℕ → ℝ := fun k => δ / (k + 1) with hδs
  have hδpos : ∀ k, 0 < δs k := fun k => by simp only [hδs]; positivity
  have hδle : ∀ k, δs k ≤ δ := fun k =>
    div_le_self hδ.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hδ0 : Tendsto δs atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul δ
    simpa [hδs, div_eq_mul_inv] using h
  have hC : IsCompact (cthickening δ K) := isClosed_cthickening.isCompact
  let g : ℕ → X →ᵇ ℝ := fun k => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (thickenedIndicator (hδpos k) K x : ℝ))
    (NNReal.continuous_coe.comp (thickenedIndicator (hδpos k) K).continuous) 1
    fun x => by
      rw [Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast thickenedIndicator_le_one (hδpos k) K x
  have hg_apply : ∀ k x, g k x = (thickenedIndicator (hδpos k) K x : ℝ) := fun _ _ => rfl
  have hg0 : ∀ k, ∀ x ∉ cthickening δ K, g k x = 0 := fun k x hx => by
    have hx' : x ∉ thickening (δs k) K := fun h =>
      hx (thickening_subset_cthickening_of_le (hδle k) K h)
    rw [hg_apply, thickenedIndicator_zero (hδpos k) K hx', NNReal.coe_zero]
  have hg1 : ∀ k x, ‖g k x‖ ≤ 1 := fun k x => by
    rw [hg_apply, Real.norm_eq_abs, NNReal.abs_eq]
    exact_mod_cast thickenedIndicator_le_one (hδpos k) K x
  have hgK : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    have h := (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδpos hδ0 K)) x
    rw [hK.isClosed.closure_eq] at h
    have h2 := (NNReal.continuous_coe.tendsto _).comp h
    simp only [Function.comp_def] at h2
    simp only [hg_apply]
    convert h2 using 2
    by_cases hx : x ∈ K <;> simp [hx]
  have hl : Tendsto (fun k => ∫ x, g k x ∂(μ : Measure X)) atTop
      (𝓝 ((μ : Measure X).real K)) := by
    rw [← integral_indicator_one hK.measurableSet]
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (g k).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hg1 k)) (ae_of_all _ hgK)
  have hf : ContinuousOn f (cthickening δ K) := (continuousOn_limit hfn hlim).mono hδS
  have hfK : IntegrableOn f K ν :=
    ((continuousOn_limit hfn hlim).mono hKS).integrableOn_compact hK
  have hr : Tendsto (fun k => ∫ x, g k x * f x ∂ν) atTop (𝓝 (∫ x in K, f x ∂ν)) := by
    have he : ∀ k, ∫ x, g k x * f x ∂ν = ∫ x in cthickening δ K, g k x * f x ∂ν := fun k =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg0 k x hx, zero_mul]).symm
    have he' : ∫ x in K, f x ∂ν = ∫ x in cthickening δ K, K.indicator f x ∂ν := by
      rw [setIntegral_indicator hK.measurableSet,
        inter_eq_right.2 (self_subset_cthickening K)]
    simp only [he, he']
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun k => ?_)
      (hf.integrableOn_compact hC).norm (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact ((g k).continuous.continuousOn.mul hf).aestronglyMeasurable
        isClosed_cthickening.measurableSet
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 k x)
    · have h := (hgK x).mul_const (f x)
      rwa [show K.indicator (fun _ => (1 : ℝ)) x * f x = K.indicator f x by
        by_cases hx : x ∈ K <;> simp [hx]] at h
  have heq : (μ : Measure X).real K = ∫ x in K, f x ∂ν :=
    tendsto_nhds_unique hl (hr.congr fun k =>
      (integral_eq_integral_mul_of_support hfn hfn₀ hμs hμ hlim (g k) hC hδS (hg0 k)).symm)
  rw [withDensity_apply _ hK.measurableSet, ← ofReal_measureReal (measure_ne_top _ _), heq,
    ofReal_integral_eq_lintegral_ofReal hfK]
  exact (ae_restrict_iff' hK.measurableSet).2
    (ae_of_all _ fun x hx => limit_nonneg hfn₀ hlim (Finset.mem_coe.not.1 (hKS hx)))

variable (hS : ∀ s ∈ S, ν {s} = 0)

include hfn hfn₀ hμs hμ hlim hS in
/-- Off the finite set the limit measure is the limit density. -/
theorem restrict_compl_eq_withDensity :
    (μ : Measure X).restrict (S : Set X)ᶜ = ν.withDensity fun x => ENNReal.ofReal (f x) := by
  set m := ν.withDensity fun x => ENNReal.ofReal (f x)
  have hmS : m (S : Set X) = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [← sum_measure_singleton]
    exact Finset.sum_eq_zero hS
  obtain ⟨F, hF, hFS, hFU, hFm⟩ :=
    IsOpen.exists_iUnion_isClosed (S.finite_toSet.isClosed.isOpen_compl)
  have hclosed : ∀ C : Set X, IsClosed C → (μ : Measure X).restrict (S : Set X)ᶜ C = m C := by
    intro C hC
    have hmono : Monotone fun j => C ∩ F j := fun i j h => inter_subset_inter_right _ (hFm h)
    rw [Measure.restrict_apply hC.measurableSet, ← measure_sdiff_null (s := C) hmS, sdiff_eq,
      ← hFU, inter_iUnion, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr fun j => apply_eq_withDensity_of_isCompact hfn hfn₀ hμs hμ hlim
      (hC.inter (hF j)).isCompact (inter_subset_right.trans (hFS j))
  exact ext_of_generate_finite {C : Set X | IsClosed C}
    (by rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed hclosed (hclosed _ isClosed_univ)

include hfn hfn₀ hμs hμ hlim hS in
/-- **The defect.**  The weak limit is the limit density plus point masses on the finite set. -/
theorem eq_withDensity_add_sum_dirac :
    (μ : Measure X) = (ν.withDensity fun x => ENNReal.ofReal (f x)) +
      ∑ s ∈ S, (μ : Measure X) {s} • Measure.dirac s := by
  classical
  rw [← restrict_compl_eq_withDensity hfn hfn₀ hμs hμ hlim hS]
  ext A hA
  have hAS : (μ : Measure X) (A ∩ (S : Set X)) =
      ∑ s ∈ S, (μ : Measure X) {s} * A.indicator 1 s := by
    rw [show A ∩ (S : Set X) = ((S.filter fun s => s ∈ A : Finset X) : Set X) by
        ext; simp [and_comm],
      ← sum_measure_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ A <;> simp [hs]
  rw [Measure.add_apply, Measure.restrict_apply hA, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  rw [← hAS, ← sdiff_eq]
  exact (measure_sdiff_add_inter A S.measurableSet).symm

include hfn hfn₀ hμs hμ hlim hS in
/-- The limit density is integrable. -/
theorem integrable_of_tendsto_locallyUniformlyOn : Integrable f ν := by
  refine ⟨(aemeasurable_limit hS hfn hlim).aestronglyMeasurable, ?_⟩
  have hnn : 0 ≤ᵐ[ν] f := by
    have hnull : ν (S : Set X) = 0 := by
      rw [← sum_measure_singleton]
      exact Finset.sum_eq_zero hS
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) hnull)
    by_contra h
    exact hx (limit_nonneg hfn₀ hlim (Finset.mem_coe.not.1 h))
  rw [hasFiniteIntegral_iff_ofReal hnn, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ,
    ← restrict_compl_eq_withDensity hfn hfn₀ hμs hμ hlim hS]
  exact measure_lt_top _ _

include hfn hfn₀ hμs hμ hlim hS in
/-- **Convergence against test functions**, with the defect. -/
theorem tendsto_integral_mul_of_locallyUniformlyOn {g : X → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ x, g x * fn n x ∂ν) atTop
      (𝓝 ((∫ x, g x * f x ∂ν) + ∑ s ∈ S, (μ : Measure X).real {s} * g s)) := by
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) gb
  have hf := integrable_of_tendsto_locallyUniformlyOn hfn hfn₀ hμs hμ hlim hS
  have hm := restrict_compl_eq_withDensity hfn hfn₀ hμs hμ hlim hS
  have : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (f x)) := hm ▸ inferInstance
  have hint : ∫ x, g x ∂(μ : Measure X) =
      (∫ x, g x * f x ∂ν) + ∑ s ∈ S, (μ : Measure X).real {s} * g s := by
    have hi : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable g m := fun m _ => gb.integrable m
    rw [← integral_add_compl S.measurableSet.compl (hi _), hm, compl_compl,
      setIntegral_finset S (hi _).integrableOn]
    congr 1
    · rw [integral_withDensity_eq_integral_toReal_smul₀
        (aemeasurable_limit hS hfn hlim).ennreal_ofReal
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      have hnull : ν (S : Set X) = 0 := by
        rw [← sum_measure_singleton]
        exact Finset.sum_eq_zero hS
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
      rw [smul_eq_mul, ENNReal.toReal_ofReal (limit_nonneg hfn₀ hlim (Finset.mem_coe.not.1 hx)),
        mul_comm]
  have e : ∀ n, ∫ x, gb x ∂(μs n : Measure X) = ∫ x, g x * fn n x ∂ν := fun n =>
    integral_eq_integral_mul hfn hfn₀ hμs g n
  simp only [e] at h
  rw [← hint]
  exact h

include hfn hfn₀ hμs hμ hlim hS in
/-- The mass at a point of the finite set is the loss of the densities there. -/
theorem tendsto_integral_mul_sub {χ : X → ℝ} (hχ : Continuous χ) {s : X} (hs : s ∈ S)
    (hχs : χ s = 1) (hχS : ∀ t ∈ S, t ≠ s → χ t = 0) :
    Tendsto (fun n => (∫ x, χ x * fn n x ∂ν) - ∫ x, χ x * f x ∂ν) atTop
      (𝓝 ((μ : Measure X).real {s})) := by
  have h := (tendsto_integral_mul_of_locallyUniformlyOn hfn hfn₀ hμs hμ hlim hS hχ).sub_const
    (∫ x, χ x * f x ∂ν)
  rwa [add_sub_cancel_left, Finset.sum_eq_single s (fun t ht hts => by simp [hχS t ht hts])
    fun h => absurd hs h, hχs, mul_one] at h

end MeasureTheory.FiniteMeasure
