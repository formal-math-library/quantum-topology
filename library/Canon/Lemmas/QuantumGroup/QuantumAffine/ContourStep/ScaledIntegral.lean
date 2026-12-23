import Canon.Lemmas.Checks.PathResidues
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Contour integrals of functions of a multiple of the variable

The integral of `f z * g (x * z)` along a path is an analytic function of `x`, where `g` is analytic
at all points `x * z`.  Near `0` its expansion is given by that of `g`.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.analyticAt_curveIntegral`
* `QuantumGroup.QuantumAffine.ContourStep.eventually_hasSum_curveIntegral`
-/

noncomputable section

open Filter Topology MeasureTheory Checks.PathResidues
open scoped unitInterval

namespace QuantumGroup.QuantumAffine.ContourStep

variable {a b : ℂ} {γ : Path a b} (hγ : IsContour γ) {f g : ℂ → ℂ} (hf : ∀ t, ContinuousAt f (γ t))
include hγ hf

/-- The derivative of the integral in the factor. -/
theorem hasDerivAt_curveIntegral {x : ℂ} (hg : ∀ t, AnalyticAt ℂ g (x * γ t)) :
    HasDerivAt (fun x => ∫ᶜ z in γ, form (fun z => f z * g (x * z)) z)
      (∫ᶜ z in γ, form (fun z => f z * (z * deriv g (x * z))) z) x := by
  set e : C(ℝ, ℂ) := γ.extend
  have hcomp : ∀ {h : ℂ → ℂ} {y : ℂ} {t : I}, ContinuousAt h (y * γ t) →
      ContinuousAt (fun p : ℂ × I => h (p.1 * γ p.2)) (y, t) := fun {h y t} hh =>
    ContinuousAt.comp (f := fun p : ℂ × I => p.1 * γ p.2) hh (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_univ (X := I)).exists_bound_of_continuousOn
    (f := fun t => γ t * deriv g (x * γ t)) fun t _ => ((map_continuous γ).continuousAt.mul
      (ContinuousAt.comp (f := fun t => x * γ t) (hg t).deriv.continuousAt
        (by fun_prop))).continuousWithinAt
  have hs : ∀ᶠ y in 𝓝 x, ∀ t ∈ (Set.univ : Set I), AnalyticAt ℂ g (y * γ t) ∧
      ‖γ t * deriv g (y * γ t)‖ ≤ M + 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : ContinuousAt (fun p : ℂ × I => p.1 * γ p.2) (x, t) := by fun_prop
    have h2 : ContinuousAt (fun p : ℂ × I => ‖γ p.2 * deriv g (p.1 * γ p.2)‖) (x, t) :=
      (ContinuousAt.mul (by fun_prop) (hcomp (hg t).deriv.continuousAt)).norm
    filter_upwards [h1.eventually (hg t).eventually_analyticAt,
      h2.eventually_lt_const ((hM t trivial).trans_lt (lt_add_one M))] with p hp hp'
    exact ⟨hp, hp'.le⟩
  have hint : ∀ {h : ℂ → ℂ} {y : ℂ}, (∀ t, ContinuousAt h (y * γ t)) →
      IntervalIntegrable (fun t => (f (e t) * h (y * e t)) * deriv e t) volume 0 1 :=
    fun {h y} hh => hγ.intervalIntegrable (F := fun z => f z * h (y * z)) fun t =>
      (hf t).mul (ContinuousAt.comp (f := fun z => y * z) (hh t) (by fun_prop))
  have hint' : IntervalIntegrable (fun t => (f (e t) * (e t * deriv g (x * e t))) * deriv e t)
      volume 0 1 :=
    hγ.intervalIntegrable (F := fun z => f z * (z * deriv g (x * z))) fun t => (hf t).mul
      (continuousAt_id.mul (ContinuousAt.comp (f := fun z => x * z) (hg t).deriv.continuousAt
        (by fun_prop)))
  have hbound : IntervalIntegrable (fun t => ‖f (e t) * deriv e t‖ * (M + 1)) volume 0 1 :=
    ((hγ.intervalIntegrable hf).norm).mul_const _
  have hmem : ∀ {t : ℝ}, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 := fun {t} ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact Set.Ioc_subset_Icc_self ht
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => (f (e t) * g (y * e t)) * deriv e t)
    (F' := fun y t => (f (e t) * (e t * deriv g (y * e t))) * deriv e t)
    (bound := fun t => ‖f (e t) * deriv e t‖ * (M + 1)) (μ := volume) (a := 0) (b := 1)
    hs (hs.mono fun y hy => (intervalIntegrable_iff.1 (hint fun t =>
      (hy t trivial).1.continuousAt)).aestronglyMeasurable)
    (hint fun t => (hg t).continuousAt) (intervalIntegrable_iff.1 hint').aestronglyMeasurable
    (.of_forall fun t ht y hy => ?_) hbound (.of_forall fun t ht y hy => ?_)
  · refine (key.2.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · exact (curveIntegral_eq_intervalIntegral_deriv _ _).trans (by simp [form, e])
    · exact ((curveIntegral_eq_intervalIntegral_deriv _ _).trans (by simp [form, e])).symm
  · have h := (hy ⟨t, hmem ht⟩ trivial).2
    rw [← γ.extend_apply (hmem ht)] at h
    rw [mul_right_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · have h := (hy ⟨t, hmem ht⟩ trivial).1
    rw [← γ.extend_apply (hmem ht)] at h
    have h1 : HasDerivAt (fun y => g (y * e t)) (e t * deriv g (y * e t)) y := by
      have := h.differentiableAt.hasDerivAt.comp y ((hasDerivAt_id y).mul_const (e t))
      simpa [Function.comp_def, mul_comm] using this
    exact (h1.const_mul _).mul_const _

/-- **The integral is analytic in the factor.** -/
theorem analyticAt_curveIntegral {x : ℂ} (hg : ∀ t, AnalyticAt ℂ g (x * γ t)) :
    AnalyticAt ℂ (fun x => ∫ᶜ z in γ, form (fun z => f z * g (x * z)) z) x := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ (Set.univ : Set I), AnalyticAt ℂ g (y * γ t) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      (show ContinuousAt (fun p : ℂ × I => p.1 * γ p.2) (x, t) by fun_prop).eventually
        (hg t).eventually_analyticAt
  exact h.mono fun y hy => (hasDerivAt_curveIntegral hγ hf fun t => hy t trivial).differentiableAt

/-- **The expansion of the integral at zero.** -/
theorem eventually_hasSum_curveIntegral {c : ℕ → ℂ}
    (hc : ∀ᶠ w in 𝓝 0, HasSum (fun m => w ^ m * c m) (g w)) :
    ∀ᶠ x in 𝓝 0, HasSum (fun m => x ^ m * (c m * ∫ᶜ z in γ, form (fun z => f z * z ^ m) z))
      (∫ᶜ z in γ, form (fun z => f z * g (x * z)) z) := by
  set e : C(ℝ, ℂ) := γ.extend
  obtain ⟨r, hr, hsum⟩ := Metric.eventually_nhds_iff.1 hc
  obtain ⟨B, hB⟩ : ∃ B, ∀ m, ‖c m‖ * (r / 2) ^ m ≤ B := by
    obtain ⟨B, hB⟩ := (hsum (y := ((r / 2 : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith)).summable.tendsto_atTop_zero.norm.bddAbove_range
    refine ⟨B, fun m => (le_of_eq ?_).trans (hB ⟨m, rfl⟩)⟩
    dsimp only
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  obtain ⟨R, hR⟩ := (isCompact_univ (X := I)).exists_bound_of_continuousOn
    (f := γ) (map_continuous γ).continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 trivial)
  have hsmall : ∀ᶠ x : ℂ in 𝓝 0, ‖x‖ * R < r / 4 :=
    (((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).mul_const R).eventually_lt_const
      (by rw [zero_mul]; positivity))
  filter_upwards [hsmall] with x hx
  have hxe : ∀ t : I, ‖x * γ t‖ ≤ r / 4 := fun t => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hR t trivial) (norm_nonneg x)).trans hx.le
  have hmem : ∀ {t : ℝ}, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 := fun {t} ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact Set.Ioc_subset_Icc_self ht
  have hcf := hγ.intervalIntegrable hf
  have hint : ∀ m : ℕ, IntervalIntegrable
      (fun t => (f (e t) * ((x * e t) ^ m * c m)) * deriv e t) volume 0 1 := fun m =>
    hγ.intervalIntegrable (F := fun z => f z * ((x * z) ^ m * c m)) fun t =>
      (hf t).mul (by fun_prop)
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (m : ℕ) t => (f (e t) * ((x * e t) ^ m * c m)) * deriv e t)
    (f := fun t => (f (e t) * g (x * e t)) * deriv e t) (μ := volume) (a := 0) (b := 1)
    (fun m t => ‖f (e t) * deriv e t‖ * (B * (1 / 2) ^ m))
    (fun m => (intervalIntegrable_iff.1 (hint m)).aestronglyMeasurable)
    (fun m => .of_forall fun t ht => ?_)
    (.of_forall fun t ht => (summable_geometric_two.mul_left B).mul_left _)
    ?_ (.of_forall fun t ht => ?_)
  · refine Eq.mp ?_ key
    congr 1
    · funext m
      rw [curveIntegral_eq_intervalIntegral_deriv, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [form, e, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_pow]
      ring
    · exact ((curveIntegral_eq_intervalIntegral_deriv _ _).trans (by simp [form, e])).symm
  · rw [mul_right_comm, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h := hxe ⟨t, hmem ht⟩
    rw [← γ.extend_apply (hmem ht)] at h
    rw [norm_mul, norm_pow]
    calc ‖x * e t‖ ^ m * ‖c m‖ ≤ (r / 4) ^ m * ‖c m‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h m) (norm_nonneg _)
      _ = (‖c m‖ * (r / 2) ^ m) * (1 / 2) ^ m := by
          rw [mul_assoc, ← mul_pow]; ring
      _ ≤ B * (1 / 2) ^ m := mul_le_mul_of_nonneg_right (hB m) (by positivity)
  · simp only [tsum_mul_left]
    exact hcf.norm.mul_const _
  · have h := hxe ⟨t, hmem ht⟩
    rw [← γ.extend_apply (hmem ht)] at h
    exact ((hsum (y := x * e t) (by rw [dist_zero_right]; exact h.trans_lt (by linarith))).mul_left
      _).mul_right _

omit hγ hf

/-- Functions can be integrated along segments. -/
theorem isContour_segment (a b : ℂ) : IsContour (Path.segment a b) := by
  have h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (Path.segment a b).extend (b - a) t := fun t ht =>
    (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t)).congr_of_eventuallyEq <| by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact Path.eqOn_extend_segment a b hs
  refine ⟨?_, ?_⟩
  · convert Set.countable_empty
    exact Set.eq_empty_of_forall_notMem fun t ht => ht.2 (h t ht.1).differentiableAt
  · refine IntervalIntegrable.congr_ae (f := fun _ => b - a) intervalIntegrable_const ?_
    rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (h t ht).deriv.symm

/-- **A primitive**, by integration along the segments from `0`. -/
theorem hasDerivAt_mul_curveIntegral_segment {x : ℂ} (hg : ∀ y ∈ segment ℝ 0 x, AnalyticAt ℂ g y) :
    HasDerivAt (fun x => x * ∫ᶜ z in Path.segment 0 1, form (fun z => g (x * z)) z) (g x) x := by
  have hγ := isContour_segment 0 1
  have hg' : ∀ t, AnalyticAt ℂ g (x * Path.segment (0 : ℂ) 1 t) := fun t => hg _
    ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel _ _, by
      simp [AffineMap.lineMap_apply, mul_comm]⟩
  have h1 := hasDerivAt_curveIntegral hγ (f := fun _ => 1) (fun _ => continuousAt_const) hg'
  simp only [one_mul] at h1
  refine ((hasDerivAt_id x).mul h1).congr_deriv ?_
  have hc : ∀ t, ContinuousAt (fun z => g (x * z)) (Path.segment (0 : ℂ) 1 t) := fun t =>
    ContinuousAt.comp (f := fun z => x * z) (hg' t).continuousAt (by fun_prop)
  have hd : ∀ t, ContinuousAt (fun z => z * deriv g (x * z)) (Path.segment (0 : ℂ) 1 t) := fun t =>
    continuousAt_id.mul (ContinuousAt.comp (f := fun z => x * z) (hg' t).deriv.continuousAt
      (by fun_prop))
  have key := hγ.curveIntegral_eq_sub (F := fun z => g (x * z) + x * (z * deriv g (x * z)))
    (G := fun z => z * g (x * z)) (fun t => (hc t).add (continuousAt_const.mul (hd t))) fun t => by
      refine ((hasDerivAt_id _).mul ((hg' t).differentiableAt.hasDerivAt.comp _
        ((hasDerivAt_id _).const_mul x))).congr_deriv ?_
      simp
      ring
  have e : form (fun z => g (x * z) + x * (z * deriv g (x * z))) = fun z =>
      form (fun z => g (x * z)) z + form (fun z => x * (z * deriv g (x * z))) z :=
    funext fun z => add_smul _ _ (ContinuousLinearMap.id ℂ ℂ)
  have hd' : ∀ t, ContinuousAt (fun z => x * (z * deriv g (x * z))) (Path.segment (0 : ℂ) 1 t) :=
    fun t => continuousAt_const.mul (hd t)
  simp only [e] at key
  rw [curveIntegral_fun_add (hγ.curveIntegrable hc) (hγ.curveIntegrable hd'),
    curveIntegral_const_mul] at key
  simpa using key

end QuantumGroup.QuantumAffine.ContourStep
