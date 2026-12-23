/-
The areas of small discs for measures with a radial vector field.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small discs

Let `r` be a function and `X` a vector field with `X r = r` whose divergence for a measure is two up
to `C r`. Then the measure of the set where `r < s` is a constant times `s ^ 2`, up to a factor
`1 + O(s)` that depends on `C` alone.

## Main results

* `SeibergWitten.VortexSurface.IsDiscMeasure.mul_integral_le`: discs of different radii.
* `SeibergWitten.VortexSurface.IsDiscMeasure.exists_tendsto`: small discs.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {X : Type*} [MeasurableSpace X] {r δ : X → ℝ} {C b : ℝ} {ν : Measure X}
  [IsFiniteMeasure ν]

/-- The divergence theorem for a function of `r` with the derivative `-k`. -/
theorem IsDiscMeasure.integral_eq (h : IsDiscMeasure r δ b ν) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) {s t : ℝ} (hs : 0 < s) (htb : t ^ 2 ≤ b) (ht : 0 ≤ t) {k : ℝ → ℝ}
    (hk : Continuous k) (hk0 : ∀ y, y ∉ Ioo s t → k y = 0) :
    Integrable (fun x => r x * k (r x)) ν ∧ Integrable (fun x => δ x * (∫ y in r x..t, k y)) ν ∧
      ∫ x, r x * k (r x) ∂ν = ∫ x, δ x * (∫ y in r x..t, k y) ∂ν := by
  set χ : ℝ → ℝ := fun x => ∫ y in x..t, k y with hχ
  have hd (x : ℝ) : HasDerivAt χ (-k x) x :=
    intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  have hχ1 : ContDiff ℝ 1 χ := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [show deriv χ = fun x => -k x from funext fun x => (hd x).deriv]
    exact hk.neg
  have hχt (x : ℝ) (hx : t ≤ x) : χ x = 0 := by
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_ge hx] at hy
    exact hk0 y fun h => hy.1.not_gt h.2
  have hχs (x : ℝ) (hx : x ≤ s) : χ x = χ s := by
    refine (intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable x s)
      (hk.intervalIntegrable s t)).symm.trans (add_eq_right.2 ?_)
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hx] at hy
    exact hk0 y fun h => hy.2.not_gt h.1
  have hc (q : ℝ) (hq : 0 ≤ q) : ContDiffAt ℝ 1 (fun q => χ √q) q := by
    rcases hq.eq_or_lt with rfl | hq
    · refine (contDiffAt_const (c := χ s)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < s ^ 2 by positivity)] with q hq
      exact hχs _ ((sqrt_lt' hs).2 hq).le
    · exact hχ1.contDiffAt.comp q (contDiffAt_id.sqrt hq.ne')
  obtain ⟨h1, h2⟩ := h (fun q => χ √q) hc fun q hq => hχt _ (by
    rw [← sqrt_sq ht]
    exact sqrt_le_sqrt (htb.trans hq))
  have h3 (x : X) : 2 * r x ^ 2 * deriv (fun q => χ √q) (r x ^ 2) + δ x * χ √(r x ^ 2) =
      δ x * χ (r x) - r x * k (r x) := by
    rw [sqrt_sq (hr0 x)]
    rcases (hr0 x).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have h4 : HasDerivAt (fun q => χ √q) (-k (r x) * (1 / (2 * r x))) (r x ^ 2) := by
        have h5 := (hasDerivAt_id (r x ^ 2)).sqrt (pow_pos h0 2).ne'
        rw [id, sqrt_sq h0.le] at h5
        exact HasDerivAt.comp (r x ^ 2) (h₂ := χ) (by rw [sqrt_sq h0.le]; exact hd _) h5
      rw [h4.deriv]
      field_simp
      ring
  simp only [h3] at h1 h2
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn
    (continuous_id.mul hk).continuousOn
  have h4 : Integrable (fun x => r x * k (r x)) ν := by
    refine .of_bound (hr.mul (hk.measurable.comp hr)).aestronglyMeasurable |D|
      (ae_of_all _ fun x => ?_)
    by_cases hx : r x ∈ Icc s t
    · exact (hD _ hx).trans (le_abs_self D)
    · rw [hk0 _ fun h => hx (Ioo_subset_Icc_self h), mul_zero, norm_zero]
      exact abs_nonneg D
  have h5 : Integrable (fun x => δ x * χ (r x)) ν :=
    (h1.add h4).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  refine ⟨h4, h5, ?_⟩
  rw [integral_sub h5 h4, sub_eq_zero] at h2
  exact h2.symm

/-- A continuous function that is one on most of the interval, and zero outside. -/
private def cut (s t : ℝ) (n : ℕ) (y : ℝ) : ℝ := max 0 (min 1 (n * min (y - s) (t - y)))

private theorem cut_mem (s t : ℝ) (n : ℕ) (y : ℝ) : cut s t n y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_cut (s t : ℝ) (n : ℕ) : Continuous (cut s t n) := by
  unfold cut
  fun_prop

private theorem cut_eq_zero {s t y : ℝ} (n : ℕ) (hy : y ∉ Ioo s t) : cut s t n y = 0 := by
  refine max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg ?_))
  by_contra h
  have h1 := lt_min_iff.1 (not_le.1 h)
  exact hy ⟨sub_pos.1 h1.1, sub_pos.1 h1.2⟩

private theorem tendsto_cut {s t y : ℝ} (hy : y ∈ Ioo s t) :
    Tendsto (fun n => cut s t n y) atTop (𝓝 1) := by
  have h1 : 0 < min (y - s) (t - y) := lt_min (sub_pos.2 hy.1) (sub_pos.2 hy.2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h1).eventually_ge_atTop 1] with n hn
  rw [cut, min_eq_left hn, max_eq_right zero_le_one]

/-- The integrals of a function over most of an interval. -/
private theorem tendsto_integral_cut {w : ℝ → ℝ} (hw : Continuous w) {s t y : ℝ} (hy : s ≤ y)
    (hyt : y ≤ t) : Tendsto (fun n => ∫ z in y..t, cut s t n z * w z) atTop
      (𝓝 (∫ z in y..t, w z)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun z => |w z|)
    (.of_forall fun n => ((continuous_cut s t n).mul hw).aestronglyMeasurable)
    (.of_forall fun n => ae_of_all _ fun z _ => ?_) (hw.abs.intervalIntegrable _ _) ?_
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cut_mem s t n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_mem s t n z).2
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with z hz hz'
    rw [uIoc_of_le hyt] at hz'
    simpa using (tendsto_cut ⟨hy.trans_lt hz'.1, lt_of_le_of_ne hz'.2 hz⟩).mul_const (w z)

private theorem hasDerivAt_weight (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => -(exp (-(c * y)) / y ^ 2)) ((2 / y + c) * (exp (-(c * y)) / y ^ 2)) y := by
  have h1 : HasDerivAt (fun y => exp (-(c * y))) (exp (-(c * y)) * -c) y := by
    simpa using ((hasDerivAt_id y).const_mul c).neg.exp
  refine (h1.fun_div (hasDerivAt_pow 2 y) (pow_pos hy 2).ne').neg.congr_deriv ?_
  field_simp
  push_cast
  ring

/-- **The growth of discs**, compared with an exponential. -/
theorem IsDiscMeasure.mul_integral_le (h : IsDiscMeasure r δ b ν) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) {a c : ℝ} (hδ : ∀ x, r x ^ 2 < b → a * (δ x - (2 + c * r x)) ≤ 0)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htb : t ^ 2 ≤ b) (hct : ∀ y ∈ Icc s t, 0 ≤ 2 + c * y) :
    a * (exp (-(c * t)) / t ^ 2 * ∫ x in {x | r x < t}, (2 + c * r x) ∂ν) ≤
      a * (exp (-(c * s)) / s ^ 2 * ∫ x in {x | r x ≤ s}, (2 + c * r x) ∂ν) := by
  have ht : 0 < t := hs.trans hst
  set Q : ℝ → ℝ := fun y => exp (-(c * y)) / y ^ 2 with hQ
  set w : ℝ → ℝ := fun y => (2 / max y s + c) * Q (max y s) with hw
  have hm (y : ℝ) : 0 < max y s := hs.trans_le (le_max_right _ _)
  have hwc : Continuous w := by
    have h1 : Continuous fun y => max y s := by fun_prop
    exact ((continuous_const.div h1 fun y => (hm y).ne').add continuous_const).mul
      ((continuous_const.mul h1).neg.rexp.div (h1.pow 2) fun y => (pow_pos (hm y) 2).ne')
  let k (n : ℕ) (y : ℝ) : ℝ := cut s t n y * w y
  have hk (n : ℕ) : Continuous (k n) := (continuous_cut s t n).mul hwc
  have hk0 (n : ℕ) (y : ℝ) (hy : y ∉ Ioo s t) : k n y = 0 := by
    show cut s t n y * w y = 0
    rw [cut_eq_zero n hy, zero_mul]
  have hk1 (n : ℕ) (y : ℝ) : 0 ≤ k n y := by
    by_cases hy : y ∈ Ioo s t
    · refine mul_nonneg (cut_mem s t n y).1 (mul_nonneg ?_ (by positivity))
      rw [max_eq_left hy.1.le]
      have h1 : 2 / y + c = (2 + c * y) / y := by
        have := (hs.trans hy.1).ne'
        field_simp
      rw [h1]
      exact div_nonneg (hct y ⟨hy.1.le, hy.2.le⟩) (hs.trans hy.1).le
    · rw [hk0 n y hy]
  let χ (n : ℕ) (y : ℝ) : ℝ := ∫ z in y..t, k n z
  have hχc (n : ℕ) : Continuous (χ n) := continuous_iff_continuousAt.2 fun y =>
    (intervalIntegral.integral_hasDerivAt_left ((hk n).intervalIntegrable _ _)
      ((hk n).stronglyMeasurableAtFilter _ _) (hk n).continuousAt).continuousAt
  have hχ0 (n : ℕ) (y : ℝ) (hy : t ≤ y) : χ n y = 0 := by
    refine (intervalIntegral.integral_congr fun z hz => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_ge hy] at hz
    exact hk0 n z fun h => hz.1.not_gt h.2
  have hχ1 (n : ℕ) (y : ℝ) : 0 ≤ χ n y := by
    rcases le_total t y with hy | hy
    · exact (hχ0 n y hy).ge
    · exact intervalIntegral.integral_nonneg hy fun z _ => hk1 n z
  have hlim (y : ℝ) (hy : y < t) :
      Tendsto (fun n => χ n y) atTop (𝓝 (Q (max y s) - Q t)) := by
    have h1 : (∫ z in max y s..t, w z) = Q (max y s) - Q t := by
      have h2 : max y s ≤ t := max_le hy.le hst.le
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -Q y) (fun z hz => ?_)
        (hwc.intervalIntegrable _ _)]
      · ring
      · rw [uIcc_of_le h2] at hz
        have h3 : s ≤ z := (le_max_right _ _).trans hz.1
        show HasDerivAt _ ((2 / max z s + c) * Q (max z s)) z
        rw [max_eq_left h3]
        exact hasDerivAt_weight c (hs.trans_le h3)
    rw [← h1]
    refine (tendsto_integral_cut hwc (le_max_right y s) (max_le hy.le hst.le)).congr fun n => ?_
    refine (add_eq_right.2 ?_).symm.trans (intervalIntegral.integral_add_adjacent_intervals
      ((hk n).intervalIntegrable y (max y s)) ((hk n).intervalIntegrable _ t))
    rcases le_total s y with hsy | hsy
    · rw [max_eq_left hsy, intervalIntegral.integral_same]
    · rw [max_eq_right hsy]
      refine (intervalIntegral.integral_congr fun z hz => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hsy] at hz
      exact hk0 n z fun h => hz.2.not_gt h.1
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hwc.continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 ⟨le_rfl, ht.le⟩)
  let F (n : ℕ) (y : ℝ) : ℝ := y * k n y - (2 + c * y) * χ n y
  let f (x : X) : ℝ := {x | r x < t}.indicator (fun x => Q t * (2 + c * r x)) x -
    {x | r x ≤ s}.indicator (fun x => Q s * (2 + c * r x)) x
  have hFc (n : ℕ) : Continuous (F n) :=
    (continuous_id.mul (hk n)).sub ((by fun_prop : Continuous fun y => 2 + c * y).mul (hχc n))
  have hkW (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 t) : ‖k n y‖ ≤ W := by
    rw [norm_mul, norm_eq_abs, abs_of_nonneg (cut_mem s t n y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_mem s t n y).2).trans (hW y hy)
  have hχW (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : ‖(2 + c * y) * χ n y‖ ≤ (2 + |c| * t) * (W * t) := by
    rcases le_or_gt t y with h1 | h1
    · rw [hχ0 n y h1, mul_zero, norm_zero]
      positivity
    · rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
        rw [norm_mul, norm_eq_abs, norm_of_nonneg hy]
        exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg c)
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := W) fun z hz => ?_).trans
          (mul_le_mul_of_nonneg_left ?_ hW0)
        · rw [uIoc_of_le h1.le] at hz
          exact hkW n z ⟨hy.trans hz.1.le, hz.2⟩
        · rw [abs_of_pos (sub_pos.2 h1)]
          linarith
  have hkt (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : ‖y * k n y‖ ≤ t * W := by
    by_cases h1 : y ∈ Ioo s t
    · rw [norm_mul, norm_of_nonneg hy]
      exact mul_le_mul h1.2.le (hkW n y ⟨hy, h1.2.le⟩) (norm_nonneg _) ht.le
    · rw [hk0 n y h1, mul_zero, norm_zero]
      positivity
  have hF : Tendsto (fun n => ∫ x, F n (r x) ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => t * W + (2 + |c| * t) * (W * t))
      (fun n => ((hFc n).measurable.comp hr).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => (norm_sub_le _ _).trans
        (add_le_add (hkt n _ (hr0 x)) (hχW n _ (hr0 x)))) (ae_of_all _ fun x => ?_)
    rcases lt_or_ge (r x) t with h1 | h1
    · have h2 := (hlim (r x) h1).const_mul (2 + c * r x)
      rcases le_or_gt (r x) s with h3 | h3
      · have h4 : f x = 0 - (2 + c * r x) * (Q (max (r x) s) - Q t) := by
          simp only [f, indicator, mem_ofPred_eq, h1, h3, if_true, max_eq_right h3]
          ring
        rw [h4]
        refine (tendsto_const_nhds.sub h2).congr fun n => ?_
        show _ = r x * k n (r x) - _
        rw [hk0 n _ fun h => h3.not_gt h.1, mul_zero]
      · have h4 : f x = r x * (1 * w (r x)) - (2 + c * r x) * (Q (max (r x) s) - Q t) := by
          have h5 : r x ≠ 0 := (hs.trans h3).ne'
          simp only [f, indicator, mem_ofPred_eq, h1, h3.not_ge, if_true, if_false, hw,
            max_eq_left h3.le]
          field_simp
          ring
        rw [h4]
        exact (((tendsto_cut ⟨h3, h1⟩).mul_const (w (r x))).const_mul (r x)).sub h2
    · have h4 : f x = 0 := by
        simp [f, indicator, h1.not_gt, (hst.trans_le h1).not_ge]
      rw [h4]
      refine tendsto_const_nhds.congr fun n => ?_
      show _ = r x * k n (r x) - (2 + c * r x) * χ n (r x)
      rw [hk0 n _ fun h => h1.not_gt h.2, hχ0 n _ h1, mul_zero, mul_zero, sub_zero]
  have h0 (n : ℕ) : a * ∫ x, F n (r x) ∂ν ≤ 0 := by
    obtain ⟨h1, h2, h3⟩ := h.integral_eq hr hr0 hs htb ht.le (hk n) (hk0 n)
    have h4 : Integrable (fun x => (2 + c * r x) * χ n (r x)) ν :=
      .of_bound (((by fun_prop : Continuous fun y => 2 + c * y).mul (hχc n)).measurable.comp
        hr).aestronglyMeasurable _ (ae_of_all _ fun x => hχW n _ (hr0 x))
    rw [integral_sub h1 h4, h3, ← integral_sub h2 h4, ← integral_const_mul]
    refine integral_nonpos fun x => ?_
    rcases le_or_gt t (r x) with h5 | h5
    · have h6 : (∫ y in r x..t, k n y) = 0 := hχ0 n _ h5
      simp [h6, hχ0 n _ h5]
    · have h6 := mul_nonpos_of_nonpos_of_nonneg
        (hδ x ((pow_lt_pow_left₀ h5 (hr0 x) two_ne_zero).trans_le htb)) (hχ1 n (r x))
      refine le_of_eq_of_le ?_ h6
      show a * (δ x * χ n (r x) - (2 + c * r x) * χ n (r x)) = _
      ring
  have h1 := le_of_tendsto' (hF.const_mul a) h0
  have hm1 : MeasurableSet {x | r x < t} := measurableSet_lt hr measurable_const
  have hm2 : MeasurableSet {x | r x ≤ s} := measurableSet_le hr measurable_const
  have hi {S : Set X} (hS : MeasurableSet S) {T : ℝ} (hT : ∀ x ∈ S, r x ≤ T) (q : ℝ) :
      Integrable (S.indicator fun x => q * (2 + c * r x)) ν := by
    have h2 := (((hr.const_mul c).const_add 2).const_mul q).indicator hS
    refine .of_bound h2.aestronglyMeasurable (|q| * (2 + |c| * |T|)) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul, norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (by simp) ?_))
        (abs_nonneg q)
      rw [norm_mul, norm_eq_abs, norm_of_nonneg (hr0 x)]
      exact mul_le_mul_of_nonneg_left ((hT x hx).trans (le_abs_self T)) (abs_nonneg c)
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  rw [integral_sub (hi hm1 (fun x hx => le_of_lt hx) _) (hi hm2 (fun x hx => hx) _),
    integral_indicator hm1, integral_indicator hm2, integral_const_mul, integral_const_mul,
    mul_sub, sub_nonpos] at h1
  exact h1

/-- **Small discs**: the measure of a disc of radius `s` is nearly a multiple of its area. -/
theorem IsDiscMeasure.exists_tendsto (hC : 0 ≤ C) (hb : 0 < b) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hδ : ∀ x, r x ^ 2 < b → |δ x - 2| ≤ C * r x)
    (h : IsDiscMeasure r δ b ν) : ∃ L, 0 ≤ L ∧
      Tendsto (fun s => ν.real {x | r x < s} / s ^ 2) (𝓝[>] 0) (𝓝 L) ∧
      ∀ s, 0 < s → s ^ 2 ≤ b → C * s ≤ 1 →
        |ν.real {x | r x < s} - s ^ 2 * L| ≤ 2 * C * s ^ 3 * L := by
  have hm1 (t : ℝ) : MeasurableSet {x | r x < t} := measurableSet_lt hr measurable_const
  have hm2 (s : ℝ) : MeasurableSet {x | r x ≤ s} := measurableSet_le hr measurable_const
  -- integrals and measures
  have hi (c : ℝ) {S : Set X} (hS : MeasurableSet S) {T : ℝ} (hT : ∀ x ∈ S, r x ≤ T) :
      IntegrableOn (fun x => 2 + c * r x) S ν := by
    refine .of_bound (measure_lt_top ν S) ((hr.const_mul c).const_add 2).aestronglyMeasurable
      (2 + |c| * |T|) ((ae_restrict_mem hS).mono fun x hx => ?_)
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [norm_mul, norm_eq_abs, norm_of_nonneg (hr0 x)]
    exact mul_le_mul_of_nonneg_left ((hT x hx).trans (le_abs_self T)) (abs_nonneg c)
  have hle {S : Set X} (hS : MeasurableSet S) {T : ℝ} (hT : ∀ x ∈ S, r x ≤ T) (c a : ℝ)
      (ha : ∀ x ∈ S, 2 + c * r x ≤ a) : ∫ x in S, (2 + c * r x) ∂ν ≤ a * ν.real S := by
    refine (setIntegral_mono_on (hi c hS hT) integrableOn_const hS ha).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hge {S : Set X} (hS : MeasurableSet S) {T : ℝ} (hT : ∀ x ∈ S, r x ≤ T) (c a : ℝ)
      (ha : ∀ x ∈ S, a ≤ 2 + c * r x) : a * ν.real S ≤ ∫ x in S, (2 + c * r x) ∂ν := by
    refine le_of_eq_of_le ?_ (setIntegral_mono_on integrableOn_const (hi c hS hT) hS ha)
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h1 {s t : ℝ} (hs : 0 < s) (hst : s < t) (htb : t ^ 2 ≤ b) :
      exp (-(C * t)) / t ^ 2 * (2 * ν.real {x | r x < t}) ≤
        exp (-(C * s)) / s ^ 2 * ((2 + C * s) * ν.real {x | r x ≤ s}) := by
    have h2 := h.mul_integral_le hr hr0 (a := 1) (c := C) (fun x hx => by
      linarith [(abs_le.1 (hδ x hx)).2]) hs hst htb fun y hy =>
        add_nonneg zero_le_two (mul_nonneg hC (hs.le.trans hy.1))
    rw [one_mul, one_mul] at h2
    refine (mul_le_mul_of_nonneg_left (hge (hm1 t) (fun x hx => le_of_lt hx) C 2 fun x _ =>
      le_add_of_nonneg_right (mul_nonneg hC (hr0 x))) (by positivity)).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_left (hle (hm2 s) (fun x hx => hx) C _ fun x hx =>
      add_le_add_right (mul_le_mul_of_nonneg_left hx hC) 2) (by positivity)
  set u : ℝ → ℝ := fun t => exp (C * t) / t ^ 2 * ∫ x in {x | r x < t}, (2 + -C * r x) ∂ν with hu
  have h2 {s t : ℝ} (hs : 0 < s) (hst : s < t) (htb : t ^ 2 ≤ b) (htC : C * t ≤ 1) :
      u s ≤ u t := by
    have h3 := h.mul_integral_le hr hr0 (a := -1) (c := -C) (fun x hx => by
      linarith [(abs_le.1 (hδ x hx)).1]) hs hst htb fun y hy => by
        linarith [mul_le_mul_of_nonneg_left hy.2 hC]
    rw [neg_one_mul, neg_one_mul, neg_le_neg_iff, neg_mul, neg_neg, neg_mul, neg_neg] at h3
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi (-C) (hm2 s) fun x hx => hx)
      ((ae_restrict_mem (hm2 s)).mono fun x (hx : r x ≤ s) => ?_)
        (ae_of_all _ fun x hx => le_of_lt hx)) (by positivity)).trans h3
    show 0 ≤ 2 + -C * r x
    linarith [mul_le_mul_of_nonneg_left (hx.trans hst.le) hC]
  have h3 {t : ℝ} (ht : 0 < t) : u t ≤ 2 * exp (C * t) * (ν.real {x | r x < t} / t ^ 2) ∧
      (2 - C * t) * exp (C * t) * (ν.real {x | r x < t} / t ^ 2) ≤ u t := by
    constructor
    · refine (mul_le_mul_of_nonneg_left (hle (hm1 t) (fun x hx => le_of_lt hx) (-C) 2 fun x _ => ?_)
        (by positivity)).trans_eq (by ring)
      linarith [mul_nonneg hC (hr0 x)]
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hge (hm1 t) (fun x hx => le_of_lt hx)
        (-C) (2 - C * t) fun x hx => ?_) (by positivity))
      · ring
      · linarith [mul_le_mul_of_nonneg_left (le_of_lt hx) hC]
  have h0 {t : ℝ} (ht : 0 < t) : 0 ≤ ν.real {x | r x < t} / t ^ 2 := by positivity
  -- the limit
  obtain ⟨t₀, ht₀, ht₀b, ht₀C⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ^ 2 ≤ b ∧ C * t₀ ≤ 1 := by
    refine ⟨min √b (C + 1)⁻¹, lt_min (sqrt_pos.2 hb) (by positivity), ?_, ?_⟩
    · exact (pow_le_pow_left₀ (le_min (sqrt_nonneg b) (by positivity)) (min_le_left _ _) 2).trans_eq
        (sq_sqrt hb.le)
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
  have ht (t : ℝ) (ht : t ∈ Ioo 0 t₀) : t ^ 2 ≤ b ∧ C * t ≤ 1 :=
    ⟨(pow_le_pow_left₀ ht.1.le ht.2.le 2).trans ht₀b,
      (mul_le_mul_of_nonneg_left ht.2.le hC).trans ht₀C⟩
  have hu0 (t : ℝ) (ht' : t ∈ Ioo 0 t₀) : 0 ≤ u t :=
    (mul_nonneg (mul_nonneg (by linarith [(ht t ht').2]) (exp_pos _).le) (h0 ht'.1)).trans
      (h3 ht'.1).2
  have hL := MonotoneOn.tendsto_nhdsWithin_Ioo_right (f := u) (nonempty_Ioo.2 ht₀)
    (fun s hs t ht' hst => by
      rcases hst.eq_or_lt with rfl | hst
      · exact le_rfl
      · exact h2 hs.1 hst (ht t ht').1 (ht t ht').2) ⟨0, by rintro _ ⟨t, ht', rfl⟩; exact hu0 t ht'⟩
  set L' := sInf (u '' Ioo 0 t₀)
  have hL0 : 0 ≤ L' := ge_of_tendsto hL (by
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht' using hu0 t ht')
  have hc {f : ℝ → ℝ} (hf : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hexp (t : ℝ) : exp (C * t) * exp (-(C * t)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hN : Tendsto (fun t => ν.real {x | r x < t} / t ^ 2) (𝓝[>] 0) (𝓝 (L' / 2)) := by
    have h4 : Tendsto (fun t => u t * (exp (-(C * t)) / 2)) (𝓝[>] 0) (𝓝 (L' / 2)) := by
      have h5 := hL.mul (hc (f := fun t => exp (-(C * t)) / 2) (by fun_prop))
      simpa [div_eq_mul_inv] using h5
    have h5 : Tendsto (fun t => u t * (exp (-(C * t)) / (2 - C * t))) (𝓝[>] 0) (𝓝 (L' / 2)) := by
      have h5 := hL.mul (hc (f := fun t => exp (-(C * t)) / (2 - C * t))
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)))
      simpa [div_eq_mul_inv] using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h5 ?_ ?_
    all_goals filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht'
    all_goals obtain ⟨h6, h7⟩ := h3 ht'.1
    all_goals have h8 := hexp t
    · have h9 := mul_le_mul_of_nonneg_right h6 (exp_pos (-(C * t))).le
      have h10 : 2 * exp (C * t) * (ν.real {x | r x < t} / t ^ 2) * exp (-(C * t)) =
          2 * (ν.real {x | r x < t} / t ^ 2) := by
        linear_combination (2 * (ν.real {x | r x < t} / t ^ 2)) * h8
      linarith
    · have h9 := mul_le_mul_of_nonneg_right h7 (exp_pos (-(C * t))).le
      have h10 : (2 - C * t) * exp (C * t) * (ν.real {x | r x < t} / t ^ 2) * exp (-(C * t)) =
          (ν.real {x | r x < t} / t ^ 2) * (2 - C * t) := by
        linear_combination ((2 - C * t) * (ν.real {x | r x < t} / t ^ 2)) * h8
      rw [← mul_div_assoc, le_div_iff₀ (by linarith [(ht t ht').2])]
      linarith
  refine ⟨L' / 2, by positivity, hN, fun t ht' htb htC => ?_⟩
  have h4 : L' ≤ u t := le_of_tendsto hL (by
    filter_upwards [Ioo_mem_nhdsGT ht'] with s hs using h2 hs.1 hs.2 htb htC)
  have h5 : exp (-(C * t)) * (ν.real {x | r x < t} / t ^ 2) ≤ L' / 2 := by
    have h6 : Tendsto (fun s : ℝ => s * (1 + s)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using hc (f := fun s : ℝ => s * (1 + s)) (by fun_prop)
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact mul_pos hs (by linarith)
    have h7 := (hN.comp h6).mul (hc (f := fun s => exp (-(C * s)) * (1 + C * s / 2) * (1 + s) ^ 2)
      (by fun_prop))
    have h8 : L' / 2 * (exp (-(C * 0)) * (1 + C * 0 / 2) * (1 + 0) ^ 2) = L' / 2 := by simp
    rw [h8] at h7
    refine ge_of_tendsto h7 ?_
    filter_upwards [Ioo_mem_nhdsGT ht'] with s hs
    have h9 := h1 hs.1 hs.2 htb
    have h10 : ν.real {x | r x ≤ s} ≤ ν.real {x | r x < s * (1 + s)} :=
      measureReal_mono fun x (hx : r x ≤ s) => hx.trans_lt (by nlinarith [hs.1])
    have h11 := h9.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10
      (add_nonneg zero_le_two (mul_nonneg hC hs.1.le))) (by positivity))
    have hs0 := hs.1.ne'
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have h12 : exp (-(C * s)) / s ^ 2 * ((2 + C * s) * ν.real {x | r x < s * (1 + s)}) =
        2 * (ν.real {x | r x < s * (1 + s)} / (s * (1 + s)) ^ 2 *
          (exp (-(C * s)) * (1 + C * s / 2) * (1 + s) ^ 2)) := by
      field_simp
    rw [h12] at h11
    have h13 : exp (-(C * t)) / t ^ 2 * (2 * ν.real {x | r x < t}) =
      2 * (exp (-(C * t)) * (ν.real {x | r x < t} / t ^ 2)) := by ring
    rw [h13] at h11
    exact le_of_mul_le_mul_left h11 two_pos
  set N := ν.real {x | r x < t} / t ^ 2 with hNt
  have h6 := h4.trans (h3 ht').1
  have h7 : 0 ≤ C * t := mul_nonneg hC ht'.le
  have h8 := abs_exp_sub_one_le (x := C * t) (by rwa [abs_of_nonneg h7])
  rw [abs_of_nonneg h7] at h8
  have h9 := (abs_le.1 h8).2
  have h10 : N ≤ exp (C * t) * (L' / 2) := by
    have h11 := mul_le_mul_of_nonneg_left h5 (exp_pos (C * t)).le
    rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h11
  have h11 : (1 - C * t) * (L' / 2) ≤ N := by
    have h12 : L' / 2 ≤ exp (C * t) * N := by linarith
    have h13 := mul_le_mul_of_nonneg_left h12 (exp_pos (-(C * t))).le
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h13
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h13
    linarith [add_one_le_exp (-(C * t))]
  have h12 : ν.real {x | r x < t} = t ^ 2 * N := by
    rw [hNt]
    field_simp
  have h13 : 0 ≤ C * t * (L' / 2) := mul_nonneg h7 (by positivity)
  have h14 : |N - L' / 2| ≤ 2 * (C * t) * (L' / 2) := by
    have h15 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ L' / 2 by positivity)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [h12, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
  refine (mul_le_mul_of_nonneg_left h14 (sq_nonneg t)).trans_eq ?_
  ring

end SeibergWitten.VortexSurface
