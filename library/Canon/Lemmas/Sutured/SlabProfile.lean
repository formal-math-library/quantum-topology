/-
Real profiles across the slab of a sheet.
-/
import Canon.Lemmas.Sutured.Profile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Profiles across the slab of a sheet

Across the slab the speed has four zeros, at `-3`, `-1`, `1` and `3`, linear near each of them, and
is one beyond `±4`.  The barrier is a function that does not decrease along the speed, is
`-1/τ` beyond `±4`, and has at the four zeros the signs `+`, `-`, `+`, `-`.  Where the barrier is
small it increases at a rate bounded below.

## Main definitions

* `Sutured.SlabProfile.speed`, `Sutured.SlabProfile.barrier`

## Main results

* `Sutured.SlabProfile.deriv_barrier_mul_speed_pos`, `deriv_barrier_mul_speed_nonneg`
* `Sutured.SlabProfile.exists_rate_of_abs_barrier_le`
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Sutured.SlabProfile

/-- A saturated linear function: `5 t / 2` near zero, `±1` for `1/2 ≤ |t|`. -/
def kink (t : ℝ) : ℝ := Profile.saturate (5 * t) / 2

/-- The speed across the slab: linear at its four zeros `±1`, `±3`, one beyond `±4`. -/
def speed (τ : ℝ) : ℝ := kink (τ + 3) * kink (τ + 1) * kink (τ - 1) * kink (τ - 3)

/-- A polynomial with critical points at the zeros of the speed. -/
def wave (τ : ℝ) : ℝ := τ ^ 5 / 5 - 10 / 3 * τ ^ 3 + 9 * τ

/-- The weight of the outer formula: zero for `|τ| ≤ 31/10`, one for `17/5 ≤ |τ|`. -/
def blend (τ : ℝ) : ℝ := smoothTransition ((τ ^ 2 - 961 / 100) / (39 / 20))

/-- The barrier across the slab. -/
def barrier (τ : ℝ) : ℝ := (1 - blend τ) * wave τ + blend τ * -τ⁻¹

theorem contDiff_kink : ContDiff ℝ ∞ kink :=
  (Profile.contDiff_saturate.comp (contDiff_const.mul contDiff_id)).div_const 2

theorem contDiff_speed : ContDiff ℝ ∞ speed :=
  (((contDiff_kink.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_kink.comp (contDiff_id.add contDiff_const))).mul
    (contDiff_kink.comp (contDiff_id.sub contDiff_const))).mul
    (contDiff_kink.comp (contDiff_id.sub contDiff_const))

theorem kink_of_abs_le {t : ℝ} (h : |t| ≤ 3 / 10) : kink t = 5 * t / 2 := by
  rw [kink, Profile.saturate_of_abs_le (by rw [abs_mul]; norm_num; linarith)]

theorem kink_eq_one {t : ℝ} (h : 1 / 2 ≤ t) : kink t = 1 := by
  rw [kink, Profile.saturate_eq_two (by linarith)]; norm_num

theorem kink_eq_neg_one {t : ℝ} (h : t ≤ -(1 / 2)) : kink t = -1 := by
  rw [kink, Profile.saturate_eq_neg_two (by linarith)]; norm_num

theorem kink_zero : kink 0 = 0 := by simpa using kink_of_abs_le (t := 0) (by norm_num)

theorem kink_pos {t : ℝ} (h : 0 < t) : 0 < kink t := by
  rcases le_or_gt t (3 / 10) with ht | ht
  · rw [kink_of_abs_le (by rw [abs_of_pos h]; exact ht)]; positivity
  · have := Profile.three_halves_le_saturate (t := 5 * t) (by linarith)
    rw [kink]; linarith

theorem kink_neg {t : ℝ} (h : t < 0) : kink t < 0 := by
  rcases le_or_gt (-(3 / 10)) t with ht | ht
  · rw [kink_of_abs_le (by rw [abs_of_neg h]; linarith)]; linarith
  · have := Profile.saturate_le_neg_three_halves (t := 5 * t) (by linarith)
    rw [kink]; linarith

/-- The saturated function has the sign of its variable. -/
theorem kink_mul_self_pos {t : ℝ} (h : t ≠ 0) : 0 < t * kink t := by
  rcases lt_or_gt_of_ne h with h | h
  · exact mul_pos_of_neg_of_neg h (kink_neg h)
  · exact mul_pos h (kink_pos h)

theorem kink_eq_zero {t : ℝ} : kink t = 0 ↔ t = 0 :=
  ⟨fun h => by_contra fun h0 => by simpa [h] using kink_mul_self_pos h0, fun h => h ▸ kink_zero⟩

theorem speed_eq_zero {τ : ℝ} : speed τ = 0 ↔ τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 := by
  simp [speed, kink_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

theorem speed_of_four_le {τ : ℝ} (h : 4 ≤ |τ|) : speed τ = 1 := by
  unfold speed
  rcases le_abs.1 h with h | h
  · rw [kink_eq_one (by linarith), kink_eq_one (by linarith), kink_eq_one (by linarith),
      kink_eq_one (by linarith)]
    norm_num
  · rw [kink_eq_neg_one (by linarith), kink_eq_neg_one (by linarith),
      kink_eq_neg_one (by linarith), kink_eq_neg_one (by linarith)]
    norm_num

/-- Near `±1` and `±3` the speed is linear, with rates `-5/2` at `-3` and `1`, `5/2` at `-1` and
`3`. -/
theorem speed_linear {τ : ℝ} :
    (|τ + 3| ≤ 3 / 10 → speed τ = -(5 / 2) * (τ + 3)) ∧
    (|τ + 1| ≤ 3 / 10 → speed τ = 5 / 2 * (τ + 1)) ∧
    (|τ - 1| ≤ 3 / 10 → speed τ = -(5 / 2) * (τ - 1)) ∧
    (|τ - 3| ≤ 3 / 10 → speed τ = 5 / 2 * (τ - 3)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := abs_le.1 h <;> unfold speed
  · rw [kink_of_abs_le h, kink_eq_neg_one (t := τ + 1) (by linarith),
      kink_eq_neg_one (t := τ - 1) (by linarith), kink_eq_neg_one (t := τ - 3) (by linarith)]
    ring
  · rw [kink_of_abs_le h, kink_eq_one (t := τ + 3) (by linarith),
      kink_eq_neg_one (t := τ - 1) (by linarith), kink_eq_neg_one (t := τ - 3) (by linarith)]
    ring
  · rw [kink_of_abs_le h, kink_eq_one (t := τ + 3) (by linarith),
      kink_eq_one (t := τ + 1) (by linarith), kink_eq_neg_one (t := τ - 3) (by linarith)]
    ring
  · rw [kink_of_abs_le h, kink_eq_one (t := τ + 3) (by linarith),
      kink_eq_one (t := τ + 1) (by linarith), kink_eq_one (t := τ - 1) (by linarith)]
    ring

theorem hasDerivAt_wave (τ : ℝ) : HasDerivAt wave ((τ ^ 2 - 1) * (τ ^ 2 - 9)) τ := by
  unfold wave
  refine HasDerivAt.congr_deriv ((((hasDerivAt_pow 5 τ).div_const 5).sub
    ((hasDerivAt_pow 3 τ).const_mul (10 / 3))).add ((hasDerivAt_id τ).const_mul 9)) ?_
  norm_num
  ring

/-- The speed has the sign of the derivative of the polynomial. -/
theorem wave_mul_speed_pos {τ : ℝ} (h : speed τ ≠ 0) :
    0 < (τ ^ 2 - 1) * (τ ^ 2 - 9) * speed τ := by
  simp only [ne_eq, speed_eq_zero, not_or] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  have e : (τ ^ 2 - 1) * (τ ^ 2 - 9) * speed τ = (τ + 3) * kink (τ + 3) * ((τ + 1) * kink (τ + 1))
      * ((τ - 1) * kink (τ - 1)) * ((τ - 3) * kink (τ - 3)) := by unfold speed; ring
  rw [e]
  exact mul_pos (mul_pos (mul_pos (kink_mul_self_pos fun h => ha (by linarith))
    (kink_mul_self_pos fun h => hb (by linarith))) (kink_mul_self_pos fun h => hc (by linarith)))
    (kink_mul_self_pos fun h => hd (by linarith))

theorem blend_nonneg (τ : ℝ) : 0 ≤ blend τ := smoothTransition.nonneg _

theorem blend_le_one (τ : ℝ) : blend τ ≤ 1 := smoothTransition.le_one _

theorem blend_eq_zero {τ : ℝ} (h : |τ| ≤ 31 / 10) : blend τ = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith [sq_abs τ, abs_nonneg τ]

theorem blend_eq_one {τ : ℝ} (h : 17 / 5 ≤ |τ|) : blend τ = 1 := by
  refine smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 ?_)
  nlinarith [sq_abs τ]

/-- Beyond `±4` the barrier is `-1/τ`. -/
theorem barrier_of_four_le {τ : ℝ} (h : 4 ≤ |τ|) : barrier τ = -τ⁻¹ := by
  rw [barrier, blend_eq_one (by linarith)]; ring

theorem barrier_of_abs_le {τ : ℝ} (h : |τ| ≤ 31 / 10) : barrier τ = wave τ := by
  rw [barrier, blend_eq_zero h]; ring

/-- Near a point inside the middle part the barrier is the polynomial. -/
theorem barrier_eventuallyEq {τ : ℝ} (h : |τ| < 31 / 10) : barrier =ᶠ[𝓝 τ] wave := by
  have ho : IsOpen {y : ℝ | |y| < 31 / 10} := isOpen_lt continuous_abs continuous_const
  filter_upwards [ho.mem_nhds h] with y hy
  exact barrier_of_abs_le (le_of_lt hy)

/-- The signs of the barrier at the zeros of the speed. -/
theorem barrier_signs : 0 < barrier (-3) ∧ barrier (-1) < 0 ∧ 0 < barrier 1 ∧ barrier 3 < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [barrier_of_abs_le (by norm_num)] <;> norm_num [wave]

theorem contDiff_barrier : ContDiff ℝ ∞ barrier := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  have hwave : ContDiff ℝ ∞ wave := by unfold wave; fun_prop
  by_cases h : |τ| < 31 / 10
  · exact hwave.contDiffAt.congr_of_eventuallyEq (barrier_eventuallyEq h)
  · have h0 : τ ≠ 0 := fun e => by subst e; norm_num at h
    have hb : ContDiffAt ℝ ∞ blend τ := (smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)).contDiffAt
    exact ((contDiffAt_const.sub hb).mul hwave.contDiffAt).add
      (hb.mul (contDiffAt_inv ℝ h0).neg)

/-- Where the weight changes, the polynomial is below `-1/τ` for positive `τ`. -/
theorem wave_blend_gap {τ : ℝ} (h1 : 961 / 100 ≤ τ ^ 2) (h2 : τ ^ 2 ≤ 289 / 25) :
    0 ≤ τ * (-τ⁻¹ - wave τ) := by
  have h0 : τ ≠ 0 := fun e => by subst e; norm_num at h1
  have hw : τ * wave τ = τ ^ 2 * ((τ ^ 2) ^ 2 / 5 - 10 / 3 * τ ^ 2 + 9) := by unfold wave; ring
  rw [mul_sub, mul_neg, mul_inv_cancel₀ h0, hw]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The derivative of the weight. -/
theorem hasDerivAt_blend (τ : ℝ) :
    HasDerivAt blend (deriv smoothTransition ((τ ^ 2 - 961 / 100) / (39 / 20)) *
      (2 * τ / (39 / 20))) τ := by
  have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 - 961 / 100) / (39 / 20)) (2 * τ / (39 / 20)) τ := by
    simpa using (((hasDerivAt_pow 2 τ).sub_const _).div_const (39 / 20))
  exact ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp
    τ h1

theorem deriv_smoothTransition_eq_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) :
    deriv smoothTransition x = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [smoothTransition.zero_of_nonpos h]; exact smoothTransition.nonneg y
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [smoothTransition.one_of_one_le h]; exact smoothTransition.le_one y

/-- The barrier increases along the speed off its zeros. -/
theorem deriv_barrier_mul_speed_pos {τ : ℝ} (hne : speed τ ≠ 0) :
    0 < deriv barrier τ * speed τ := by
  have hwave := hasDerivAt_wave τ
  have hP : 0 < (τ ^ 2 - 1) * (τ ^ 2 - 9) * speed τ := wave_mul_speed_pos hne
  by_cases h : |τ| < 31 / 10
  · have : deriv barrier τ = deriv wave τ := (barrier_eventuallyEq h).deriv_eq
    rw [this, hwave.deriv]; exact hP
  · have h0 : τ ≠ 0 := fun e => by subst e; norm_num at h
    have hsq : 961 / 100 ≤ τ ^ 2 := by nlinarith [sq_abs τ, not_lt.1 h]
    have hd : HasDerivAt (fun x => (1 - blend x) * wave x + blend x * -x⁻¹) _ τ :=
      (((hasDerivAt_blend τ).const_sub 1).mul hwave).add
        ((hasDerivAt_blend τ).mul (hasDerivAt_inv h0).neg)
    set x := (τ ^ 2 - 961 / 100) / (39 / 20) with hx
    have hsp : 0 < speed τ := by
      have hw : 0 < (τ ^ 2 - 1) * (τ ^ 2 - 9) := mul_pos (by linarith) (by linarith)
      by_contra hneg
      exact absurd (wave_mul_speed_pos hne) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hw.le
        (not_lt.1 hneg)))
    have hst : 0 ≤ deriv smoothTransition x := smoothTransition.monotone.deriv_nonneg
    have hmix : 0 ≤ deriv smoothTransition x * (2 * τ / (39 / 20)) * (-τ⁻¹ - wave τ) := by
      rcases le_or_gt (τ ^ 2) (289 / 25) with hle | hgt
      · have := wave_blend_gap hsq hle
        have e : deriv smoothTransition x * (2 * τ / (39 / 20)) * (-τ⁻¹ - wave τ) =
            deriv smoothTransition x * (2 / (39 / 20)) * (τ * (-τ⁻¹ - wave τ)) := by ring
        rw [e]; positivity
      · rw [deriv_smoothTransition_eq_zero (Or.inr (by
          rw [hx, le_div_iff₀ (by norm_num)]; linarith))]
        simp
    have hw9 : 0 < (τ ^ 2 - 1) * (τ ^ 2 - 9) := mul_pos (by linarith) (by linarith)
    have hb : 0 < (τ ^ 2)⁻¹ := by positivity
    rw [show barrier = fun x => (1 - blend x) * wave x + blend x * -x⁻¹ from rfl, hd.deriv]
    refine mul_pos ?_ hsp
    rcases eq_or_lt_of_le (blend_le_one τ) with h1 | h1
    · rw [h1]
      linarith
    · linarith [mul_pos (sub_pos.2 h1) hw9, mul_nonneg (blend_nonneg τ) hb.le]

/-- The barrier does not decrease along the speed. -/
theorem deriv_barrier_mul_speed_nonneg (τ : ℝ) : 0 ≤ deriv barrier τ * speed τ := by
  by_cases h : speed τ = 0
  · simp [h]
  · exact (deriv_barrier_mul_speed_pos h).le

/-- Where the barrier is small it increases along the speed at a rate bounded below. -/
theorem exists_rate_of_abs_barrier_le :
    ∃ δ > 0, ∀ τ ∈ Icc (-4 : ℝ) 4, |barrier τ| < δ → δ ≤ deriv barrier τ * speed τ := by
  have hcont : Continuous fun τ => max |barrier τ| (deriv barrier τ * speed τ) :=
    contDiff_barrier.continuous.abs.max
      ((contDiff_barrier.continuous_deriv (by simp)).mul contDiff_speed.continuous)
  obtain ⟨τ₀, -, hmin⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) hcont.continuousOn
  refine ⟨max |barrier τ₀| (deriv barrier τ₀ * speed τ₀), ?_, fun τ hτ hlt => ?_⟩
  · by_cases hz : barrier τ₀ = 0
    · refine lt_max_of_lt_right ?_
      have hlt : |τ₀| < 31 / 10 := by
        by_contra hge
        have h0 : τ₀ ≠ 0 := fun e => by subst e; norm_num at hge
        have hsq : 961 / 100 ≤ τ₀ ^ 2 := by nlinarith [sq_abs τ₀, not_lt.1 hge]
        have hb := congrArg (τ₀ * ·) hz
        simp only [barrier, mul_zero] at hb
        rcases le_or_gt (τ₀ ^ 2) (289 / 25) with hle | hgt
        · have hg := wave_blend_gap hsq hle
          rw [mul_sub, mul_neg, mul_inv_cancel₀ h0] at hg
          nlinarith [blend_nonneg τ₀, blend_le_one τ₀, mul_inv_cancel₀ h0]
        · rw [blend_eq_one (by nlinarith [sq_abs τ₀, abs_nonneg τ₀])] at hb
          simp [h0] at hb
      have hd : deriv barrier τ₀ = (τ₀ ^ 2 - 1) * (τ₀ ^ 2 - 9) :=
        (barrier_eventuallyEq hlt).deriv_eq.trans (hasDerivAt_wave τ₀).deriv
      rw [hd]
      refine wave_mul_speed_pos fun e => ?_
      have hs := barrier_signs
      rcases speed_eq_zero.1 e with rfl | rfl | rfl | rfl <;> simp [hz] at hs
    · exact lt_max_of_lt_left (abs_pos.2 hz)
  · have hm : max |barrier τ₀| (deriv barrier τ₀ * speed τ₀) ≤
        max |barrier τ| (deriv barrier τ * speed τ) := hmin hτ
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hlt)
    · exact h

end Sutured.SlabProfile
