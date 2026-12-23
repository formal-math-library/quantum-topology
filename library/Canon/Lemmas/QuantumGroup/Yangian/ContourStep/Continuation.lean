/-
Analytic continuation of contour integrals in a parameter, and of rational functions.
-/
import Canon.Lemmas.Checks.PathResidues
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.Continuation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Continuation of contour integrals and of rational functions

The integral of `f z * G (x, z)` along a path is an analytic function of `x`.  A rational function,
given by its expansion at infinity, has no pole on a connected set on which an analytic function
agrees with it near one point.

## Main results

* `QuantumGroup.Yangian.ContourStep.analyticAt_curveIntegral_prod`
* `QuantumGroup.Yangian.ContourStep.notMem_poles_and_value_eq_of_isPreconnected`
-/

noncomputable section

open Filter Topology MeasureTheory Checks.PathResidues Bornology Polynomial LinearRecurrence
open scoped unitInterval

namespace QuantumGroup.Yangian.ContourStep

/-- **Integrals along a path are analytic in a parameter.** -/
theorem analyticAt_curveIntegral_prod {a b : ℂ} {γ : Path a b} (hγ : IsContour γ) {f : ℂ → ℂ}
    (hf : ∀ t, ContinuousAt f (γ t)) {G : ℂ × ℂ → ℂ} {x : ℂ} (hG : ∀ t, AnalyticAt ℂ G (x, γ t)) :
    AnalyticAt ℂ (fun x => ∫ᶜ z in γ, form (fun z => f z * G (x, z)) z) x := by
  set e : C(ℝ, ℂ) := γ.extend
  set D : ℂ × ℂ → ℂ := fun p => fderiv ℂ G p (1, 0)
  have hD {p : ℂ × ℂ} (h : AnalyticAt ℂ G p) : ContinuousAt D p :=
    h.fderiv.continuousAt.clm_apply continuousAt_const
  have hcomp {h : ℂ × ℂ → ℂ} {y : ℂ} {t : I} (hh : ContinuousAt h (y, γ t)) :
      ContinuousAt (fun p : ℂ × I => h (p.1, γ p.2)) (y, t) :=
    ContinuousAt.comp (f := fun p : ℂ × I => (p.1, γ p.2)) hh (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_univ (X := I)).exists_bound_of_continuousOn
    (f := fun t => D (x, γ t)) fun t _ => (ContinuousAt.comp (f := fun t => (x, γ t)) (hD (hG t))
      (by fun_prop)).continuousWithinAt
  have hs : ∀ᶠ y in 𝓝 x, ∀ t ∈ (Set.univ : Set I), AnalyticAt ℂ G (y, γ t) ∧
      ‖D (y, γ t)‖ ≤ M + 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : ContinuousAt (fun p : ℂ × I => (p.1, γ p.2)) (x, t) := by fun_prop
    filter_upwards [h1.eventually (hG t).eventually_analyticAt,
      (hcomp (hD (hG t))).norm.eventually_lt_const ((hM t trivial).trans_lt (lt_add_one M))]
      with p hp hp'
    exact ⟨hp, hp'.le⟩
  have hint {h : ℂ × ℂ → ℂ} {y : ℂ} (hh : ∀ t, ContinuousAt h (y, γ t)) :
      IntervalIntegrable (fun t => (f (e t) * h (y, e t)) * deriv e t) volume 0 1 :=
    hγ.intervalIntegrable (F := fun z => f z * h (y, z)) fun t =>
      (hf t).mul (ContinuousAt.comp (f := fun z => (y, z)) (hh t) (by fun_prop))
  have hmem {t : ℝ} (ht : t ∈ Set.uIoc (0 : ℝ) 1) : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact Set.Ioc_subset_Icc_self ht
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [eventually_eventually_nhds.2 hs] with y hy
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => (f (e t) * G (y, e t)) * deriv e t)
    (F' := fun y t => (f (e t) * D (y, e t)) * deriv e t)
    (bound := fun t => ‖f (e t) * deriv e t‖ * (M + 1)) (μ := volume) (a := 0) (b := 1)
    hy (hy.mono fun y hy => (intervalIntegrable_iff.1 (hint fun t =>
      (hy t trivial).1.continuousAt)).aestronglyMeasurable)
    (hint fun t => (hy.self_of_nhds t trivial).1.continuousAt)
    (intervalIntegrable_iff.1 (hint fun t => hD (hy.self_of_nhds t trivial).1)).aestronglyMeasurable
    (.of_forall fun t ht y hy => ?_) (((hγ.intervalIntegrable hf).norm).mul_const _)
    (.of_forall fun t ht y hy => ?_)
  · refine (key.2.congr_of_eventuallyEq (.of_forall fun y => ?_)).differentiableAt
    exact (curveIntegral_eq_intervalIntegral_deriv _ _).trans (by simp [form, e])
  · have h := (hy ⟨t, hmem ht⟩ trivial).2
    rw [← γ.extend_apply (hmem ht)] at h
    rw [mul_right_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · have h := (hy ⟨t, hmem ht⟩ trivial).1
    rw [← γ.extend_apply (hmem ht)] at h
    exact ((h.differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id y).prodMk (hasDerivAt_const y (e t)))).const_mul _).mul_const _

/-- **Continuation of a rational function**: it has no pole on a connected set on which a function
is analytic that agrees with it near one point. -/
theorem notMem_poles_and_value_eq_of_isPreconnected {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] {c : ℕ → M} (hc : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) {f : ℂ → M}
    {U : Set ℂ} (hU : IsPreconnected U) (hf : ∀ z ∈ U, AnalyticAt ℂ f z) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : RationalSeries.value c =ᶠ[𝓝[≠] z₀] f) {z : ℂ} (hz : z ∈ U) :
    z ∉ RationalSeries.poles c ∧ RationalSeries.value c z = f z := by
  obtain ⟨P, K, hP, -⟩ := GTL.exists_isAdapted hc
  have hmer : MeromorphicOn (fun z => RationalSeries.value c z - f z) U := fun z hz =>
    (GTL.meromorphicAt_value hP z).fun_sub (hf z hz).meromorphicAt
  have h0 : meromorphicOrderAt (fun z => RationalSeries.value c z - f z) z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz => sub_eq_zero.2 hz)
  have h1 : meromorphicOrderAt (fun z => RationalSeries.value c z - f z) z = ⊤ := by
    by_contra hne
    exact (hmer.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨z, hz⟩, hU⟩).1 ⟨⟨z, hz⟩, hne⟩
      ⟨z₀, hz₀⟩ h0
  exact QuantumAffine.ContourStep.notMem_poles_and_value_eq hc (hf z hz)
    ((meromorphicOrderAt_eq_top_iff.1 h1).mono fun z hz => sub_eq_zero.1 hz)

/-- What holds far out holds near some point of an unbounded set. -/
theorem exists_mem_eventually_nhds {U : Set ℂ} (hU : ¬ IsBounded U) {P : ℂ → Prop}
    (h : ∀ᶠ u in cocompact ℂ, P u) : ∃ z ∈ U, ∀ᶠ u in 𝓝 z, P u := by
  rw [← Metric.cobounded_eq_cocompact] at h
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ U, R < ‖z‖ := by
    by_contra! hne
    exact hU (isBounded_iff_forall_norm_le.2 ⟨R, hne⟩)
  refine ⟨z, hz, ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with u hu
  exact hR (le_of_lt hu)

/-- What holds far out holds at all translates of the points of finitely many curves. -/
theorem eventually_forall_path {ι : Type*} [Fintype ι] {a : ι → ℂ} {γ : ∀ k, Path (a k) (a k)}
    {P : ℂ → Prop} (h : ∀ᶠ u in cocompact ℂ, P u) :
    ∀ᶠ y in cocompact ℂ, ∀ k u, P (γ k u + y) := by
  rw [← Metric.cobounded_eq_cocompact] at h ⊢
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
  refine eventually_all.2 fun k => ?_
  obtain ⟨M, hM⟩ := (isCompact_univ (X := unitInterval)).exists_bound_of_continuousOn
    (f := γ k) (map_continuous (γ k)).continuousOn
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (R + M)] with y hy u
  refine hR ?_
  have := norm_sub_norm_le y (-γ k u)
  rw [sub_neg_eq_add, norm_neg, add_comm y] at this
  show R ≤ _
  linarith [hM u trivial]

end QuantumGroup.Yangian.ContourStep
