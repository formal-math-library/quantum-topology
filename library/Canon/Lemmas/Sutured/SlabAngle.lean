/-
The profiles of a slab as functions on the circle.
-/
import Canon.Lemmas.Sutured.SlabSlowing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The profiles of a slab on the circle

On the unit circle the slope `τ = 2 tan (θ/2) / r` is a coordinate at `1`.  The edge factor is the
barrier of `τ` over `r`, continued by `-sin θ / (2 - 2 cos θ)`, with which it agrees for `4 ≤ |τ|`.
The speed shift is what is added to the angular speed `1/2` to get the speed of the slab: then the
slope has rate `speed τ · slowing r τ / (2 r)` for `|τ| ≤ 4`, so rates one at the zeros, and the
angle has rate `1/2` for `5 ≤ |τ|`.

## Main definitions

* `Sutured.SlabAngle.slope`, `edgeFactor`, `speedShift`

## Main results

* `Sutured.SlabAngle.hasDerivAt_edgeFactor_inner`, `hasDerivAt_edgeFactor_outer`: the derivatives
  along a curve in the circle.
* `Sutured.SlabAngle.deriv_inner_nonneg`: the edge factor does not decrease along the slab's speed.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Sutured.SlabAngle

open SlabProfile

/-- The slope coordinate at `1`: `2 tan (θ/2) / r` at `exp (i θ)`. -/
def slope (r : ℝ) (w : ℂ) : ℝ := 2 * w.im / (r * (1 + w.re))

/-- One for `1/2 ≤ re w`, zero for `re w ≤ 1/4`. -/
def nearWeight (w : ℂ) : ℝ := smoothTransition (4 * w.re - 1)

/-- Zero for `|τ| ≤ 4`, one for `5 ≤ |τ|`. -/
def farWeight (τ : ℝ) : ℝ := smoothTransition ((τ ^ 2 - 16) / 9)

/-- The barrier over `r` at `1`, continued round the circle by `-sin θ / (2 - 2 cos θ)`. -/
def edgeFactor (r : ℝ) (w : ℂ) : ℝ :=
  nearWeight w * (barrier (slope r w) / r) + (1 - nearWeight w) * (-w.im / (2 * (1 - w.re)))

/-- The angular speed of the slab less `1/2`. -/
def speedShift (r : ℝ) (w : ℂ) : ℝ :=
  nearWeight w * (speed (slope r w) * slowing r (slope r w) *
    ((1 - farWeight (slope r w)) * ((1 + w.re) / 4) + farWeight (slope r w) / 2) - 1 / 2)

variable {r : ℝ} {w : ℂ}

theorem nearWeight_eq_one (h : 1 / 2 ≤ w.re) : nearWeight w = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem nearWeight_eq_zero (h : w.re ≤ 1 / 4) : nearWeight w = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem farWeight_eq_zero {τ : ℝ} (h : |τ| ≤ 4) : farWeight τ = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs τ, abs_nonneg τ]) (by norm_num))

theorem farWeight_eq_one {τ : ℝ} (h : 5 ≤ |τ|) : farWeight τ = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 (by nlinarith [sq_abs τ]))

theorem contDiff_farWeight : ContDiff ℝ ∞ farWeight :=
  smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

theorem contDiff_nearWeight : ContDiff ℝ ∞ nearWeight :=
  smoothTransition.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)

theorem nearWeight_eventuallyEq_one (h : 1 / 2 < w.re) :
    nearWeight =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with v hv
  exact nearWeight_eq_one (le_of_lt hv)

theorem nearWeight_eventuallyEq_zero (h : w.re < 1 / 4) :
    nearWeight =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with v hv
  exact nearWeight_eq_zero (le_of_lt hv)

theorem contDiffAt_slope (hr : r ≠ 0) (h : w.re ≠ -1) : ContDiffAt ℝ ∞ (slope r) w := by
  refine (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt).div
    (contDiffAt_const.mul (contDiffAt_const.add Complex.reCLM.contDiff.contDiffAt)) ?_
  exact mul_ne_zero hr fun e => h (by simpa using eq_neg_of_add_eq_zero_right e)

theorem contDiff_edgeFactor (hr : r ≠ 0) : ContDiff ℝ ∞ (edgeFactor r) := by
  have hN := contDiff_nearWeight
  have hfar : ∀ v : ℂ, v.re ≠ 1 → ContDiffAt ℝ ∞ (fun w : ℂ => -w.im / (2 * (1 - w.re))) v :=
    fun v hv => Complex.imCLM.contDiff.contDiffAt.neg.div
      (contDiffAt_const.mul (contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt))
      (mul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm hv)))
  have hin : ∀ v : ℂ, v.re ≠ -1 → ContDiffAt ℝ ∞ (fun w => barrier (slope r w) / r) v :=
    fun v hv => (contDiff_barrier.contDiffAt.comp v (contDiffAt_slope hr hv)).div_const r
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v.re (1 / 4) with h | h
  · refine (hfar v (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [nearWeight_eventuallyEq_zero h] with u hu
    simp [edgeFactor, hu]
  rcases lt_or_ge (1 / 2) v.re with h' | h'
  · refine (hin v (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [nearWeight_eventuallyEq_one h'] with u hu
    simp [edgeFactor, hu]
  · exact (hN.contDiffAt.mul (hin v (by linarith))).add
      ((contDiffAt_const.sub hN.contDiffAt).mul (hfar v (by linarith)))

theorem contDiff_speedShift (hr : r ≠ 0) : ContDiff ℝ ∞ (speedShift r) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v.re (1 / 4) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [nearWeight_eventuallyEq_zero h] with u hu
    simp [speedShift, hu]
  have hs := contDiffAt_slope (r := r) hr (show v.re ≠ -1 by linarith)
  have hf : ContDiffAt ℝ ∞ (fun w => farWeight (slope r w)) v :=
    contDiff_farWeight.contDiffAt.comp v hs
  have hv : ContDiffAt ℝ ∞ (fun w : ℂ => speed (slope r w) * slowing r (slope r w)) v :=
    (contDiff_speed.mul (contDiff_slowing r)).contDiffAt.comp v hs
  have hre : ContDiffAt ℝ ∞ (fun w : ℂ => (1 + w.re) / 4) v :=
    (contDiffAt_const.add Complex.reCLM.contDiff.contDiffAt).div_const 4
  exact contDiff_nearWeight.contDiffAt.mul ((hv.mul (((contDiffAt_const.sub hf).mul hre).add
    (hf.div_const 2))).sub contDiffAt_const)

/-- Far from `1` on the circle the slope is large. -/
theorem five_le_abs_slope (hw : w.re ^ 2 + w.im ^ 2 = 1) (hr : 0 < r) {c : ℝ}
    (hc : w.re ≤ c) (h0 : 0 ≤ w.re) (h : (10 * r) ^ 2 ≤ 1 - c ^ 2) : 5 ≤ |slope r w| := by
  have h1 : w.re ≤ 1 := by nlinarith
  have hpos : 0 < r * (1 + w.re) := by positivity
  rw [slope, abs_div, abs_of_pos hpos, le_div_iff₀ hpos, abs_mul, abs_two]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow 2 |w.im|, sq_abs]
  nlinarith [mul_le_mul hc hc h0 (h0.trans hc), mul_pow r (1 + w.re) 2]

theorem edgeFactor_eq_barrier (h : 1 / 2 ≤ w.re) : edgeFactor r w = barrier (slope r w) / r := by
  rw [edgeFactor, nearWeight_eq_one h]; ring

/-- Off the slab the edge factor is `-sin θ / (2 - 2 cos θ)`. -/
theorem edgeFactor_outer (hw : w.re ^ 2 + w.im ^ 2 = 1) (hr : r ≠ 0)
    (h : w.re ≤ 1 / 4 ∨ 4 ≤ |slope r w|) : edgeFactor r w = -w.im / (2 * (1 - w.re)) := by
  rcases le_or_gt w.re (1 / 4) with h4 | h4
  · rw [edgeFactor, nearWeight_eq_zero h4]; ring
  have hτ := h.resolve_left (not_le.2 h4)
  have him : w.im ≠ 0 := fun e => by rw [slope, e] at hτ; norm_num at hτ
  have hre : 1 - w.re ≠ 0 := fun e => him (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith))
  have hre' : 1 + w.re ≠ 0 := by linarith
  have e : barrier (slope r w) / r = -w.im / (2 * (1 - w.re)) := by
    rw [barrier_of_four_le hτ, slope]
    field_simp
    linear_combination hw
  rw [edgeFactor, e]; ring

theorem speedShift_inner (h : 1 / 2 ≤ w.re) (hτ : |slope r w| ≤ 4) :
    speedShift r w =
      speed (slope r w) * slowing r (slope r w) * ((1 + w.re) / 4) - 1 / 2 := by
  rw [speedShift, nearWeight_eq_one h, farWeight_eq_zero hτ]; ring

theorem speedShift_outer (h : w.re ≤ 1 / 4 ∨ 5 ≤ |slope r w|) : speedShift r w = 0 := by
  rcases le_or_gt w.re (1 / 4) with h4 | h4
  · rw [speedShift, nearWeight_eq_zero h4, zero_mul]
  · have hτ := h.resolve_left (not_le.2 h4)
    rw [speedShift, farWeight_eq_one hτ, speed_of_four_le (by linarith),
      slowing_of_four_le (by linarith)]; ring

/-- The factor of the speed in the angular speed is positive near `1`. -/
theorem slab_weight_pos (h : 1 / 2 ≤ w.re) (τ : ℝ) :
    0 < (1 - farWeight τ) * ((1 + w.re) / 4) + farWeight τ / 2 := by
  have h0 : 0 ≤ farWeight τ := smoothTransition.nonneg _
  have h1 : farWeight τ ≤ 1 := smoothTransition.le_one _
  nlinarith

/-- Near `1` the edge factor does not decrease along the slab's speed. -/
theorem deriv_inner_nonneg (hr : 0 < r) (h : 1 / 2 ≤ w.re) :
    0 ≤ deriv barrier (slope r w) * (1 / 2 + speedShift r w) := by
  have e : 1 / 2 + speedShift r w = speed (slope r w) * slowing r (slope r w) *
      ((1 - farWeight (slope r w)) * ((1 + w.re) / 4) + farWeight (slope r w) / 2) := by
    rw [speedShift, nearWeight_eq_one h]; ring
  rw [e, ← mul_assoc]
  exact mul_nonneg (deriv_barrier_mul_slowed_nonneg hr) (slab_weight_pos h _).le

/-- Near `1` the edge factor increases along the slab's speed off its zeros. -/
theorem deriv_inner_pos (hr : 0 < r) (h : 1 / 2 ≤ w.re) (hne : speed (slope r w) ≠ 0) :
    0 < deriv barrier (slope r w) * (1 / 2 + speedShift r w) := by
  have e : 1 / 2 + speedShift r w = speed (slope r w) * (slowing r (slope r w) *
      ((1 - farWeight (slope r w)) * ((1 + w.re) / 4) + farWeight (slope r w) / 2)) := by
    rw [speedShift, nearWeight_eq_one h]; ring
  rw [e, ← mul_assoc]
  exact mul_pos (deriv_barrier_mul_speed_pos hne)
    (mul_pos (slowing_pos hr) (slab_weight_pos h _))

theorem abs_speed_le (τ : ℝ) : |speed τ| ≤ 3 := by
  have hk : ∀ t, |kink t| ≤ 5 / 4 := fun t => by
    rw [kink, abs_le]
    rcases le_or_gt |5 * t| (3 / 2) with h | h
    · rw [Profile.saturate_of_abs_le h]
      constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
    rcases lt_abs.1 h with h | h
    · have := Profile.three_halves_le_saturate h.le
      refine ⟨by linarith, ?_⟩
      rcases le_or_gt (5 / 2) (5 * t) with h2 | h2
      · rw [Profile.saturate_eq_two h2]; norm_num
      · rw [Profile.saturate, smoothTransition.zero_of_nonpos (x := -(5 * t) - 3 / 2) (by linarith)]
        nlinarith [smoothTransition.nonneg (5 * t - 3 / 2), smoothTransition.le_one (5 * t - 3 / 2)]
    · have := Profile.saturate_le_neg_three_halves (t := 5 * t) (by linarith)
      refine ⟨?_, by linarith⟩
      rcases le_or_gt (5 * t) (-(5 / 2)) with h2 | h2
      · rw [Profile.saturate_eq_neg_two h2]; norm_num
      · rw [Profile.saturate, smoothTransition.zero_of_nonpos (x := 5 * t - 3 / 2) (by linarith)]
        nlinarith [smoothTransition.nonneg (-(5 * t) - 3 / 2),
          smoothTransition.le_one (-(5 * t) - 3 / 2)]
  unfold speed
  simp only [abs_mul]
  calc _ ≤ (5 / 4 : ℝ) * (5 / 4) * (5 / 4) * (5 / 4) := by gcongr <;> exact hk _
    _ ≤ 3 := by norm_num

theorem abs_speedShift_le (hr : 0 < r) (hr1 : r ≤ 1) (hw : |w.re| ≤ 1) :
    |speedShift r w| ≤ 2 := by
  obtain ⟨h0, h1⟩ := abs_le.1 hw
  have hn0 : 0 ≤ nearWeight w := smoothTransition.nonneg _
  have hn1 : nearWeight w ≤ 1 := smoothTransition.le_one _
  have hf0 : 0 ≤ farWeight (slope r w) := smoothTransition.nonneg _
  have hf1 : farWeight (slope r w) ≤ 1 := smoothTransition.le_one _
  set k := (1 - farWeight (slope r w)) * ((1 + w.re) / 4) + farWeight (slope r w) / 2 with hk
  have hk0 : 0 ≤ k := by rw [hk]; nlinarith
  have hk1 : k ≤ 1 / 2 := by rw [hk]; nlinarith
  set σ := slowing r (slope r w) with hσ
  have hσ0 : 0 ≤ σ := (slowing_pos hr).le
  have hσ1 : σ ≤ 1 := sub_le_self _ (mul_nonneg (by linarith) (smoothTransition.nonneg _))
  rw [speedShift, ← hk, ← hσ, abs_mul, abs_of_nonneg hn0]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hn1) ?_
  have hp : |speed (slope r w) * σ * k| ≤ 3 * 1 * (1 / 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hσ0, abs_of_nonneg hk0]
    exact mul_le_mul (mul_le_mul (abs_speed_le _) hσ1 hσ0 (by norm_num)) hk1 hk0 (by norm_num)
  exact (abs_sub _ _).trans (by rw [abs_of_pos (one_half_pos (α := ℝ))]; linarith)

/-! ### Along a curve in the circle -/

variable {γ : ℝ → ℂ} {a : ℝ} (hre : HasDerivAt (fun t => (γ t).re) (-(a * (γ 0).im)) 0)
  (him : HasDerivAt (fun t => (γ t).im) (a * (γ 0).re) 0)
include hre him

theorem hasDerivAt_slope (hw : (γ 0).re ^ 2 + (γ 0).im ^ 2 = 1) (hr : r ≠ 0)
    (h : (γ 0).re ≠ -1) :
    HasDerivAt (fun t => slope r (γ t)) (2 * a / (r * (1 + (γ 0).re))) 0 := by
  have h' : 1 + (γ 0).re ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_right e)
  refine ((him.const_mul 2).fun_div ((hre.const_add 1).const_mul r)
    (mul_ne_zero hr h')).congr_deriv ?_
  field_simp
  linear_combination a * hw

/-- The derivative of the edge factor near `1`. -/
theorem hasDerivAt_edgeFactor_inner (hw : (γ 0).re ^ 2 + (γ 0).im ^ 2 = 1) (hr : r ≠ 0)
    (h : 1 / 2 < (γ 0).re) : HasDerivAt (fun t => edgeFactor r (γ t))
      (deriv barrier (slope r (γ 0)) * (2 * a / (r * (1 + (γ 0).re))) / r) 0 := by
  refine (HasDerivAt.div_const (((contDiff_barrier.differentiable (by simp)) _).hasDerivAt.comp 0
    (hasDerivAt_slope hre him hw hr (by linarith))) r).congr_of_eventuallyEq ?_
  filter_upwards [hre.continuousAt.eventually_mem (Ioi_mem_nhds h)] with t ht
  exact edgeFactor_eq_barrier (le_of_lt ht)

/-- The derivative of the edge factor off the slab. -/
theorem hasDerivAt_edgeFactor_outer (hr : r ≠ 0) (hγ : ∀ᶠ t in 𝓝 0, (γ t).re ^ 2 + (γ t).im ^ 2 = 1)
    (h : (γ 0).re < 1 / 4 ∨ (γ 0).re ≠ -1 ∧ 4 < |slope r (γ 0)|) :
    HasDerivAt (fun t => edgeFactor r (γ t)) (a / (2 * (1 - (γ 0).re))) 0 := by
  have hw := hγ.self_of_nhds
  have h1 : 1 - (γ 0).re ≠ 0 := fun e => by
    rcases h with h | ⟨-, h⟩
    · linarith
    · have him0 : (γ 0).im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith)
      rw [slope, him0] at h; norm_num at h
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).re ≤ 1 / 4 ∨ 4 ≤ |slope r (γ t)| := by
    rcases h with h | ⟨hne, h⟩
    · filter_upwards [hre.continuousAt.eventually_mem (Iio_mem_nhds h)] with t ht
      exact Or.inl (le_of_lt ht)
    · filter_upwards [(hasDerivAt_slope hre him hw hr hne).continuousAt.abs.eventually_mem
        (Ioi_mem_nhds h)] with t ht
      exact Or.inr (le_of_lt ht)
  have hd : HasDerivAt (fun t => -(γ t).im / (2 * (1 - (γ t).re)))
      (a / (2 * (1 - (γ 0).re))) 0 := by
    refine (him.neg.fun_div ((hre.const_sub 1).const_mul 2)
      (mul_ne_zero two_ne_zero h1)).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    linear_combination a * hw
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hγ, ev] with t ht ht'
  exact edgeFactor_outer ht hr ht'

end Sutured.SlabAngle
