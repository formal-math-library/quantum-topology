/-
Smooth strictly convex functions on an interval with given germs at the ends.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex interpolation of smooth germs

Let `u` and `v` be smooth functions that are strictly convex between `a` and `b`. If the tangent of
`u` at `a` runs below the graph of `v` at `b`, and the tangent of `v` at `b` below the graph of `u`
at `a`, then some smooth strictly convex function is `u` near `a` and `v` near `b`
(`Published3.ConvexInterpolation.exists_convexInterpolation`).

The derivative of this function switches from the derivative of `u` to a nearly constant function
and from there to the derivative of `v`. The constant is chosen so that the integral is right.
-/

open Set Filter MeasureTheory MonotoneInterpolation
open scoped ContDiff Topology Interval

noncomputable section

namespace Published3.ConvexInterpolation

variable {p q : ℝ → ℝ} {a b ε c t : ℝ}

/-- The derivative of the switch vanishes outside the interval on which it switches. -/
theorem deriv_switch_eq_zero (hab : a < b) (ht : t ∉ Icc a b) : deriv (switch a b) t = 0 := by
  rcases lt_or_ge t a with h | h
  · have : switch a b =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs using switch_of_le hab (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  · have h1 : b < t := not_le.1 fun h1 => ht ⟨h, h1⟩
    have : switch a b =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with s hs using switch_of_ge hab (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]

/-- The function that switches from `p` to the line `c + ε t` near `a` and from there to `q` near
`b`. -/
def slope (p q : ℝ → ℝ) (a b ε c t : ℝ) : ℝ :=
  (1 - switch (a + ε) (a + 2 * ε) t) * p t +
    (switch (a + ε) (a + 2 * ε) t - switch (b - 2 * ε) (b - ε) t) * (c + ε * t) +
    switch (b - 2 * ε) (b - ε) t * q t

/-- The function is smooth. -/
theorem contDiff_slope (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (slope p q a b ε c) :=
  (((contDiff_const.sub (contDiff_switch _ _)).mul hp).add
    (((contDiff_switch _ _).sub (contDiff_switch _ _)).mul (by fun_prop))).add
    ((contDiff_switch _ _).mul hq)

/-- Near `a` the function is `p`. -/
theorem slope_of_le (hε : 0 < ε) (hab : a + 2 * ε ≤ b - 2 * ε) (ht : t ≤ a + ε) :
    slope p q a b ε c t = p t := by
  rw [slope, switch_of_le (by linarith) ht, switch_of_le (by linarith) (by linarith)]
  ring

/-- Near `b` the function is `q`. -/
theorem slope_of_ge (hε : 0 < ε) (hab : a + 2 * ε ≤ b - 2 * ε) (ht : b - ε ≤ t) :
    slope p q a b ε c t = q t := by
  rw [slope, switch_of_ge (by linarith) (by linarith), switch_of_ge (by linarith) ht]
  ring

/-- The function increases if `p` and `q` do and the line is above `p` near `a` and below `q` near
`b`. -/
theorem deriv_slope_pos (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hε : 0 < ε)
    (hab : a + 2 * ε ≤ b - 2 * ε) (hp' : 0 < deriv p t) (hq' : 0 < deriv q t)
    (hpc : t ∈ Icc (a + ε) (a + 2 * ε) → p t ≤ c + ε * t)
    (hqc : t ∈ Icc (b - 2 * ε) (b - ε) → c + ε * t ≤ q t) :
    0 < deriv (slope p q a b ε c) t := by
  have h1 : a + ε < a + 2 * ε := by linarith
  have h2 : b - 2 * ε < b - ε := by linarith
  have d1 := hasDerivAt_of_contDiff (contDiff_switch (a + ε) (a + 2 * ε)) t
  have d2 := hasDerivAt_of_contDiff (contDiff_switch (b - 2 * ε) (b - ε)) t
  have dL : HasDerivAt (fun t => c + ε * t) ε t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_add c
  have hd := (((d1.const_sub 1).mul (hasDerivAt_of_contDiff hp t)).add ((d1.sub d2).mul dL)).add
    (d2.mul (hasDerivAt_of_contDiff hq t))
  have hd' : deriv (slope p q a b ε c) t = _ := hd.deriv
  rw [hd', Pi.sub_apply]
  have e1 : 0 ≤ deriv (switch (a + ε) (a + 2 * ε)) t * (c + ε * t - p t) := by
    by_cases ht : t ∈ Icc (a + ε) (a + 2 * ε)
    · exact mul_nonneg (deriv_switch_nonneg h1 t) (sub_nonneg.2 (hpc ht))
    · rw [deriv_switch_eq_zero h1 ht, zero_mul]
  have e2 : 0 ≤ deriv (switch (b - 2 * ε) (b - ε)) t * (q t - (c + ε * t)) := by
    by_cases ht : t ∈ Icc (b - 2 * ε) (b - ε)
    · exact mul_nonneg (deriv_switch_nonneg h2 t) (sub_nonneg.2 (hqc ht))
    · rw [deriv_switch_eq_zero h2 ht, zero_mul]
  set x := switch (a + ε) (a + 2 * ε) t with hx
  set y := switch (b - 2 * ε) (b - ε) t with hy
  have hx1 : x ≤ 1 := switch_le_one _ _ _
  have hy0 : 0 ≤ y := switch_nonneg _ _ _
  have hxy : y ≤ x := by
    rcases le_total t (b - 2 * ε) with h | h
    · rw [hy, switch_of_le h2 h]
      exact switch_nonneg _ _ _
    · rw [hx, switch_of_ge h1 (by linarith)]
      exact switch_le_one _ _ _
  have key : 0 < (1 - x) * deriv p t + (x - y) * ε + y * deriv q t := by
    have m1 := mul_nonneg (sub_nonneg.2 hx1) hp'.le
    have m2 := mul_nonneg (sub_nonneg.2 hxy) hε.le
    have m3 := mul_nonneg hy0 hq'.le
    rcases hy0.eq_or_lt with h | h
    · rcases hxy.eq_or_lt with h' | h'
      · rw [← h', ← h]
        linarith
      · have := mul_pos (sub_pos.2 h') hε
        linarith
    · have := mul_pos h hq'
      linarith
  linarith

/-- For small `ε` the integral of the function is nearly that of the constant `c`. -/
theorem tendsto_integral_slope (hab : a < b) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (c : ℝ) :
    Tendsto (fun ε => ∫ t in a..b, slope p q a b ε c t) (𝓝[>] 0) (𝓝 (∫ _ in a..b, c)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => |p t| + (|c| + |t|) + |q t|)
    (.of_forall fun ε => (contDiff_slope hp hq).continuous.aestronglyMeasurable) ?_
    (Continuous.intervalIntegrable (by
      have := hp.continuous
      have := hq.continuous
      fun_prop) _ _) ?_
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
    refine .of_forall fun t _ => ?_
    rw [Real.norm_eq_abs, slope]
    have h1 := switch_nonneg (a + ε) (a + 2 * ε) t
    have h2 := switch_le_one (a + ε) (a + 2 * ε) t
    have h3 := switch_nonneg (b - 2 * ε) (b - ε) t
    have h4 := switch_le_one (b - 2 * ε) (b - ε) t
    have key {x y : ℝ} (hx : |x| ≤ 1) : |x * y| ≤ |y| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg y) hx
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (key ?_)
      ((key ?_).trans ((abs_add_le _ _).trans (add_le_add le_rfl (key ?_)))))) (key ?_)) <;>
      rw [abs_le] <;> constructor <;> linarith [hε.1, hε.2]
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    have htb' : t < b := lt_of_le_of_ne ht.2 htb
    have h1 : Tendsto (fun ε : ℝ => c + ε * t) (𝓝[>] 0) (𝓝 c) := by
      have : Continuous fun ε : ℝ => c + ε * t := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 ht.1)),
      Ioo_mem_nhdsGT (half_pos (sub_pos.2 htb'))] with ε h2 h3
    rw [slope, switch_of_ge (by linarith [h2.1]) (by linarith [h2.2]),
      switch_of_le (by linarith [h2.1]) (by linarith [h3.2])]
    ring

/-- The function is affine in the constant. -/
theorem slope_combination (s c₁ c₂ : ℝ) : slope p q a b ε ((1 - s) * c₁ + s * c₂) t =
    (1 - s) * slope p q a b ε c₁ t + s * slope p q a b ε c₂ t := by
  simp only [slope]
  ring

end ConvexInterpolation

open ConvexInterpolation

/-- **Convex interpolation.** Let `u` and `v` be strictly convex between `a` and `b`. If the tangent
of `u` at `a` runs below the graph of `v` at `b`, and the tangent of `v` at `b` below the graph of
`u` at `a`, then some strictly convex function is `u` near `a` and `v` near `b`. -/
theorem exists_convexInterpolation {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hu2 : ∀ t ∈ Ioc a b, 0 < deriv (deriv u) t)
    (hv2 : ∀ t ∈ Ioc a b, 0 < deriv (deriv v) t) (h1 : deriv u a * (b - a) < v b - u a)
    (h2 : v b - u a < deriv v b * (b - a)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 a] u ∧ f =ᶠ[𝓝 b] v ∧
      ∀ t ∈ Ioc a b, 0 < deriv (deriv f) t := by
  have hba := sub_pos.2 hab
  have hp : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.1 hu).2
  have hq : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.1 hv).2
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between ((lt_div_iff₀ hba).2 h1)
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between ((div_lt_iff₀ hba).2 h2)
  have near {x : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g x) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, |t - x| ≤ 2 * ε → ε * |t| < g t := by
    have hc : Continuous fun y : ℝ × ℝ => g y.2 - y.1 * |y.2| := by fun_prop
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto (0, x)).eventually_const_lt (show 0 < g x - 0 * |x| by simpa using h))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε t ht
    refine sub_pos.1 (hd (y := (ε, t)) ?_)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact ⟨by linarith [hε.2, hε.1], ht.trans_lt (by linarith [hε.2])⟩
  have hI (c : ℝ) := tendsto_integral_slope hab hp hq c
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hI
  obtain ⟨ε, ⟨⟨⟨e1, e2⟩, i1⟩, i2⟩, hε, hεab⟩ := (((((near (x := a) (g := fun t => c₁ - deriv u t)
    (continuous_const.sub hp.continuous) (sub_pos.2 hc₁)).and (near (x := b)
    (g := fun t => deriv v t - c₂) (hq.continuous.sub continuous_const) (sub_pos.2 hc₂'))).and
    ((hI c₁).eventually_lt_const (show (b - a) * c₁ < v b - u a by
      rwa [mul_comm, ← lt_div_iff₀ hba]))).and
    ((hI c₂).eventually_const_lt (show v b - u a < (b - a) * c₂ by
      rwa [mul_comm (b - a), ← div_lt_iff₀ hba]))).and
    (Ioo_mem_nhdsGT (show 0 < (b - a) / 4 by linarith))).exists
  have hε4 : a + 2 * ε ≤ b - 2 * ε := by linarith
  -- the constant with the right integral
  set I := fun c => ∫ t in a..b, slope (deriv u) (deriv v) a b ε c t with hIdef
  have hcont (c : ℝ) : Continuous (slope (deriv u) (deriv v) a b ε c) :=
    (contDiff_slope hp hq).continuous
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (1 - s) * I c₁ + s * I c₂ = v b - u a := by
    refine ⟨(v b - u a - I c₁) / (I c₂ - I c₁), ⟨div_nonneg (by linarith) (by linarith),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩, ?_⟩
    have : I c₂ - I c₁ ≠ 0 := by linarith
    field_simp
    ring
  set c := (1 - s) * c₁ + s * c₂ with hc
  have hcI : I c = v b - u a := by
    rw [← hs]
    simp only [hIdef, hc, slope_combination]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exacts [(continuous_const.mul (hcont _)).intervalIntegrable _ _,
      (continuous_const.mul (hcont _)).intervalIntegrable _ _]
  have hcc : c₁ ≤ c ∧ c ≤ c₂ := by
    have : c₁ ≤ c₂ := (hc₁'.trans hc₂).le
    constructor <;> nlinarith
  set g := slope (deriv u) (deriv v) a b ε c with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_slope hp hq
  let f t := u a + ∫ x in a..t, g x
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    ((hgs.continuous.integral_hasStrictDerivAt a t).hasDerivAt).const_add _
  have hf' : deriv f = g := funext fun t => (hf t).deriv
  have hftc {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (x y : ℝ) (h : ∀ t ∈ uIcc x y, g t = deriv w t) :
      ∫ t in x..y, g t = w y - w x := by
    rw [intervalIntegral.integral_congr h]
    exact intervalIntegral.integral_deriv_eq_sub (fun t _ => hw.differentiable (by simp) t)
      ((hw.continuous_deriv (by simp)).intervalIntegrable _ _)
  refine ⟨f, contDiff_infty_iff_deriv.2 ⟨fun t => (hf t).differentiableAt, hf' ▸ hgs⟩, ?_, ?_,
    fun t ht => ?_⟩
  · filter_upwards [Iio_mem_nhds (show a < a + ε by linarith)] with t ht
    have ht : t < a + ε := ht
    show u a + _ = _
    rw [hftc hu a t fun x hx => slope_of_le hε hε4
      ((mem_uIcc.1 hx).elim (fun h => h.2.trans ht.le) fun h => h.2.trans (by linarith))]
    ring
  · filter_upwards [Ioi_mem_nhds (show b - ε < b by linarith)] with t ht
    have ht : b - ε < t := ht
    show u a + _ = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgs.continuous.intervalIntegrable a b) (hgs.continuous.intervalIntegrable b t),
      show ∫ x in a..b, g x = v b - u a from hcI, hftc hv b t fun x hx => slope_of_ge hε hε4
        ((mem_uIcc.1 hx).elim (fun h => (by linarith : b - ε ≤ b).trans h.1)
          fun h => ht.le.trans h.1)]
    ring
  · rw [hf']
    refine deriv_slope_pos hp hq hε hε4 (hu2 t ht) (hv2 t ht) (fun h => ?_) fun h => ?_
    · have := e1 t (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
      have h3 : -|t| ≤ t := neg_abs_le t
      nlinarith
    · have := e2 t (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
      have h3 : t ≤ |t| := le_abs_self t
      nlinarith

end Published3
