import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The staircase and the smoothing of two crossing lines

The staircase of window `w` is a smooth monotone function that rises by one in every window of
half-width `w` round a whole number, is a whole number off the windows and is a whole number and
a half at whole numbers. Where two staircases differ by a half the two arguments are on one of the
axes or in both windows; in a square round a crossing these points form two intervals, which agree
with the cross outside the square of the windows.

## Main definitions

* `Canon.stair`
* `Canon.stairCross`

## Main results

* `Canon.contDiff_stair`
* `Canon.stair_sub_stair_cases`
* `Canon.nonempty_homeomorph_stairCross`
-/

noncomputable section

open Real Set Filter Topology Metric
open scoped ContDiff

namespace Canon

/-- The rise from zero to one in the window `(-w, w)`. -/
def riseWindow (w t : ℝ) : ℝ := smoothTransition (t / (2 * w) + 1 / 2)

/-- The staircase of window `w`. -/
def stair (w θ : ℝ) : ℝ := round θ + riseWindow w (θ - round θ)

variable {w : ℝ}

theorem contDiff_riseWindow : ContDiff ℝ ∞ (riseWindow w) :=
  smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const)

theorem riseWindow_of_le (hw : 0 < w) {t : ℝ} (ht : t ≤ -w) : riseWindow w t = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have : t / (2 * w) ≤ -(1 / 2) := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem riseWindow_of_ge (hw : 0 < w) {t : ℝ} (ht : w ≤ t) : riseWindow w t = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have : 1 / 2 ≤ t / (2 * w) := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

theorem riseWindow_mem_Icc (t : ℝ) : riseWindow w t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem monotone_riseWindow (hw : 0 < w) : Monotone (riseWindow w) := fun _ _ h => by
  refine smoothTransition.monotone ?_
  gcongr

theorem riseWindow_zero : riseWindow w 0 = 1 / 2 := by
  rw [riseWindow, zero_div, zero_add, smoothTransition,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp
  ring

/-- The rise takes no value twice within the window. -/
theorem eq_of_riseWindow_eq (hw : 0 < w) {s t : ℝ} (h : riseWindow w s = riseWindow w t)
    (hs : riseWindow w s ∈ Ioo (0 : ℝ) 1) : s = t := by
  have hin : ∀ u, riseWindow w u ∈ Ioo (0 : ℝ) 1 → u / (2 * w) + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hgt => ?_⟩
    · exact hu.1.ne' (smoothTransition.zero_of_nonpos hlt.le)
    · exact hu.2.ne (smoothTransition.one_of_one_le hgt.le)
  have := smoothTransition_strictMonoOn.injOn (hin s hs) (hin t (h ▸ hs)) h
  rw [add_left_inj, div_left_inj' (by positivity)] at this
  exact this

theorem eq_zero_of_riseWindow_eq_half (hw : 0 < w) {t : ℝ} (h : riseWindow w t = 1 / 2) : t = 0 :=
  eq_of_riseWindow_eq hw (h.trans riseWindow_zero.symm) (h ▸ ⟨by norm_num, by norm_num⟩)

/-- The staircase near a whole number. -/
theorem stair_eq (hw : 0 < w) (hw4 : w ≤ 1 / 4) {θ : ℝ} (n : ℤ) (h : |θ - n| ≤ 1 - w) :
    stair w θ = n + riseWindow w (θ - n) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_sub_round θ)
  have hlo : ((-2 : ℤ) : ℝ) < ((round θ - n : ℤ) : ℝ) := by push_cast; linarith
  have hhi : ((round θ - n : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
  replace hlo : -2 < round θ - n := Int.cast_lt.1 hlo
  replace hhi : round θ - n < 2 := Int.cast_lt.1 hhi
  rcases lt_trichotomy (round θ - n) 0 with hc | hc | hc
  · have : (round θ : ℝ) = n - 1 := by exact_mod_cast (by omega : round θ = n - 1)
    rw [stair, this, riseWindow_of_ge hw (by linarith : w ≤ θ - ((n : ℝ) - 1)),
      riseWindow_of_le hw (by linarith : θ - n ≤ -w)]
    ring
  · rw [stair, show round θ = n by omega]
  · have : (round θ : ℝ) = n + 1 := by exact_mod_cast (by omega : round θ = n + 1)
    rw [stair, this, riseWindow_of_le hw (by linarith : θ - ((n : ℝ) + 1) ≤ -w),
      riseWindow_of_ge hw (by linarith : w ≤ θ - n)]
    ring

theorem stair_add_intCast (θ : ℝ) (n : ℤ) : stair w (θ + n) = stair w θ + n := by
  rw [stair, stair, round_add_intCast]
  push_cast
  rw [add_sub_add_right_eq_sub]
  ring

theorem stair_intCast (n : ℤ) : stair w n = n + 1 / 2 := by
  rw [stair, round_intCast, sub_self, riseWindow_zero]

theorem contDiff_stair (hw : 0 < w) (hw4 : w ≤ 1 / 4) : ContDiff ℝ ∞ (stair w) := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  have h : ContDiff ℝ ∞ fun s => (round θ : ℝ) + riseWindow w (s - round θ) :=
    contDiff_const.add (contDiff_riseWindow.comp (contDiff_id.sub contDiff_const))
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  have hlt : |θ - round θ| < 1 - w := (abs_sub_round θ).trans_lt (by linarith)
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun s : ℝ => |s - round θ|)
    continuous_const).mem_nhds hlt] with s hs using stair_eq hw hw4 _ hs.le

theorem deriv_stair (hw : 0 < w) (hw4 : w ≤ 1 / 4) {θ : ℝ} (n : ℤ) (h : |θ - n| < 1 - w) :
    deriv (stair w) θ = deriv (riseWindow w) (θ - n) := by
  have he : stair w =ᶠ[𝓝 θ] fun s => (n : ℝ) + riseWindow w (s - n) := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun s : ℝ => |s - n|)
      continuous_const).mem_nhds h] with s hs using stair_eq hw hw4 n hs.le
  rw [he.deriv_eq, deriv_const_add, deriv_comp_sub_const]

theorem deriv_riseWindow (t : ℝ) :
    deriv (riseWindow w) t = deriv smoothTransition (t / (2 * w) + 1 / 2) * (2 * w)⁻¹ := by
  have := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (t / (2 * w) + 1 / 2)).hasDerivAt.comp t
    (((hasDerivAt_id' t).div_const (2 * w)).add_const (1 / 2))
  exact this.deriv.trans (by simp only [one_div])

/-- The staircase has positive slope in the windows. -/
theorem deriv_stair_pos (hw : 0 < w) (hw4 : w ≤ 1 / 4) {θ : ℝ} (n : ℤ) (h : |θ - n| < w) :
    0 < deriv (stair w) θ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [deriv_stair hw hw4 n (h.trans_le (by linarith)), deriv_riseWindow]
  refine mul_pos (deriv_smoothTransition_pos ?_ ?_) (by positivity)
  · have : -(1 / 2) < (θ - n) / (2 * w) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · have : (θ - n) / (2 * w) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

theorem monotone_stair (hw : 0 < w) (hw4 : w ≤ 1 / 4) : Monotone (stair w) := by
  refine monotone_of_deriv_nonneg ((contDiff_stair hw hw4).differentiable (by simp)) fun θ => ?_
  rw [deriv_stair hw hw4 (round θ) ((abs_sub_round θ).trans_lt (by linarith))]
  exact (monotone_riseWindow hw).deriv_nonneg

/-- Off the windows the staircase is a whole number, where it is flat. -/
theorem exists_stair_eq_intCast (hw : 0 < w) (hw4 : w ≤ 1 / 4) {θ : ℝ}
    (h : ∀ n : ℤ, w ≤ |θ - n|) :
    ∃ m : ℤ, stair w θ = m ∧ deriv (stair w) θ = 0 := by
  have hlt : |θ - round θ| < 1 - w := (abs_sub_round θ).trans_lt (by linarith)
  have hd := deriv_stair hw hw4 (round θ) hlt
  rcases le_abs.1 (h (round θ)) with h' | h'
  · refine ⟨round θ + 1, by rw [stair, riseWindow_of_ge hw h']; push_cast; rfl, hd.trans ?_⟩
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [riseWindow_of_ge hw h']
    exact (riseWindow_mem_Icc s).2
  · refine ⟨round θ, by rw [stair, riseWindow_of_le hw (by linarith), add_zero], hd.trans ?_⟩
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [riseWindow_of_le hw (by linarith)]
    exact (riseWindow_mem_Icc s).1

/-- Where two staircases differ by a whole number and a half, both arguments are in windows or one
of them is a whole number and the other is off the windows. -/
theorem stair_sub_stair_cases (hw : 0 < w) (hw4 : w ≤ 1 / 4) {p q : ℝ} {i : ℤ}
    (h : stair w p - stair w q = i + 1 / 2) :
    ((∃ n : ℤ, |p - n| < w) ∧ ∃ n : ℤ, |q - n| < w) ∨
      ((∀ n : ℤ, w ≤ |q - n|) ∧ ∃ n : ℤ, p = n) ∨ ((∀ n : ℤ, w ≤ |p - n|) ∧ ∃ n : ℤ, q = n) := by
  have key : ∀ {θ : ℝ} {m : ℤ}, stair w θ = m + 1 / 2 → ∃ n : ℤ, θ = n := fun {θ m} hθ => by
    have hlt : |θ - round θ| ≤ 1 - w := (abs_sub_round θ).trans (by linarith)
    rw [stair_eq hw hw4 _ hlt] at hθ
    obtain ⟨h0, h1⟩ := riseWindow_mem_Icc (w := w) (θ - round θ)
    have hlo : ((-1 : ℤ) : ℝ) < ((m - round θ : ℤ) : ℝ) := by push_cast; linarith
    have hhi : ((m - round θ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    replace hlo := Int.cast_lt.1 hlo
    replace hhi := Int.cast_lt.1 hhi
    have : riseWindow w (θ - round θ) = 1 / 2 := by
      rw [show m = round θ by omega] at hθ; linarith
    exact ⟨round θ, sub_eq_zero.1 (eq_zero_of_riseWindow_eq_half hw this)⟩
  by_cases hp : ∃ n : ℤ, |p - n| < w
  · by_cases hq : ∃ n : ℤ, |q - n| < w
    · exact .inl ⟨hp, hq⟩
    · push Not at hq
      obtain ⟨m, hm, -⟩ := exists_stair_eq_intCast hw hw4 hq
      exact .inr (.inl ⟨hq, key (m := i + m) (by push_cast; linarith)⟩)
  · push Not at hp
    obtain ⟨m, hm, -⟩ := exists_stair_eq_intCast hw hw4 hp
    exact .inr (.inr ⟨hp, key (m := m - i - 1) (by push_cast; linarith)⟩)

/-- In a square round a crossing the places where the rise of the first coordinate exceeds that
of the second by a half. -/
def stairCross (w r : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ ball (0 : ℝ × ℝ) r ∧ riseWindow w p.1 - riseWindow w p.2 = 1 / 2}

/-- The rise of the first coordinate exceeds that of the second by a half only off the open
second and fourth quarters. -/
theorem nonneg_of_riseWindow_sub_eq (hw : 0 < w) {a b : ℝ}
    (h : riseWindow w a - riseWindow w b = 1 / 2) :
    0 ≤ a ∧ b ≤ 0 ∧ (w ≤ a → b = 0) ∧ (b ≤ -w → a = 0) := by
  obtain ⟨ha0, ha1⟩ := riseWindow_mem_Icc (w := w) a
  obtain ⟨hb0, hb1⟩ := riseWindow_mem_Icc (w := w) b
  refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_, fun hle => ?_, fun hle => ?_⟩
  · have h1 := monotone_riseWindow hw hlt.le
    rw [riseWindow_zero] at h1
    exact hlt.ne (eq_zero_of_riseWindow_eq_half hw (by linarith))
  · have h1 := monotone_riseWindow hw hlt.le
    rw [riseWindow_zero] at h1
    exact hlt.ne' (eq_zero_of_riseWindow_eq_half hw (by linarith))
  · rw [riseWindow_of_ge hw hle] at h
    exact eq_zero_of_riseWindow_eq_half hw (by linarith)
  · rw [riseWindow_of_le hw hle] at h
    exact eq_zero_of_riseWindow_eq_half hw (by linarith)

/-- The rise over an interval shorter than the gap between windows is a half just when an end is
in the middle of a window. -/
theorem stair_sub_stair_eq_half_iff (hw : 0 < w) {η θ : ℝ} (hη : 2 * w < η) (hη4 : η < 1 / 4)
    (hθ : θ ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    stair w θ - stair w (θ - η) = 1 / 2 ↔ θ = 0 ∨ θ = η := by
  have hw4 : w ≤ 1 / 4 := by linarith
  have h1 : |θ - ((0 : ℤ) : ℝ)| ≤ 1 - w := by
    rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  have h2 : |θ - η - ((0 : ℤ) : ℝ)| ≤ 1 - w := by
    rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  rw [stair_eq hw hw4 0 h1, stair_eq hw hw4 0 h2]
  simp only [Int.cast_zero, sub_zero, zero_add]
  constructor
  · intro h
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · exact absurd (nonneg_of_riseWindow_sub_eq hw h).1 hlt.not_ge
    · exact .inl rfl
    · obtain ⟨-, hb, hA, hB⟩ := nonneg_of_riseWindow_sub_eq hw h
      rcases le_or_gt w θ with hwθ | hθw
      · exact .inr (sub_eq_zero.1 (hA hwθ))
      · exact absurd (hB (by linarith)) hgt.ne'
  · rintro (rfl | rfl)
    · rw [riseWindow_zero, riseWindow_of_le hw (by linarith), sub_zero]
    · rw [sub_self, riseWindow_zero, riseWindow_of_ge hw (by linarith)]
      norm_num

/-- Where the rise of the first coordinate exceeds that of the second by a half, the sum of the
coordinates determines them. -/
theorem eq_of_add_eq_of_riseWindow_sub_eq (hw : 0 < w) {p q : ℝ × ℝ}
    (hp : riseWindow w p.1 - riseWindow w p.2 = 1 / 2)
    (hq : riseWindow w q.1 - riseWindow w q.2 = 1 / 2) (h : p.1 + p.2 = q.1 + q.2) : p = q := by
  suffices key : ∀ p q : ℝ × ℝ, riseWindow w p.1 - riseWindow w p.2 = 1 / 2 →
      riseWindow w q.1 - riseWindow w q.2 = 1 / 2 → p.1 + p.2 = q.1 + q.2 → ¬ p.1 < q.1 by
    have h1 : p.1 = q.1 :=
      le_antisymm (not_lt.1 (key q p hq hp h.symm)) (not_lt.1 (key p q hp hq h))
    exact Prod.ext h1 (by linarith)
  intro p q hp hq h hlt
  have h1 := monotone_riseWindow hw hlt.le
  have h2 := monotone_riseWindow hw (by linarith : q.2 ≤ p.2)
  have e1 : riseWindow w p.1 = riseWindow w q.1 := by linarith
  have e2 : riseWindow w q.2 = riseWindow w p.2 := by linarith
  obtain ⟨hp0, hp1⟩ := riseWindow_mem_Icc (w := w) p.1
  obtain ⟨hb0, hb1⟩ := riseWindow_mem_Icc (w := w) q.2
  have hA : riseWindow w p.1 = 1 := by
    by_contra hne
    refine hlt.ne (eq_of_riseWindow_eq hw e1 ⟨?_, lt_of_le_of_ne hp1 hne⟩)
    linarith [(riseWindow_mem_Icc (w := w) p.2).1]
  have hB : riseWindow w q.2 = 0 := by
    by_contra hne
    have hlt2 : riseWindow w q.2 < 1 := by linarith [(riseWindow_mem_Icc (w := w) q.1).2]
    have := eq_of_riseWindow_eq hw e2 ⟨lt_of_le_of_ne hb0 (Ne.symm hne), hlt2⟩
    linarith
  linarith [e2]

/-- The smoothed crossing is an interval, parametrised by the sum of the coordinates. -/
theorem nonempty_homeomorph_stairCross (hw : 0 < w) {r : ℝ} (hr : w < r) :
    Nonempty (stairCross w r ≃ₜ Ioo (-r) r) := by
  let S : Set (ℝ × ℝ) :=
    {p | p ∈ closedBall (0 : ℝ × ℝ) r ∧ riseWindow w p.1 - riseWindow w p.2 = 1 / 2}
  have hball : ∀ p : ℝ × ℝ, ‖p‖ = max |p.1| |p.2| := fun p => rfl
  have hfacts : ∀ {p : ℝ × ℝ}, riseWindow w p.1 - riseWindow w p.2 = 1 / 2 →
      |p.1 + p.2| ≤ ‖p‖ ∧ ‖p‖ ≤ max |p.1 + p.2| w := fun {p} h => by
    obtain ⟨ha, hb, hA, hB⟩ := nonneg_of_riseWindow_sub_eq hw h
    rw [hball, abs_of_nonneg ha, abs_of_nonpos hb]
    refine ⟨abs_le.2 ⟨by linarith [le_max_right p.1 (-p.2)], by
      linarith [le_max_left p.1 (-p.2)]⟩, max_le ?_ ?_⟩
    · rcases le_or_gt w p.1 with hge | hlt
      · rw [hA hge, add_zero, abs_of_nonneg ha]; exact le_max_left _ _
      · exact hlt.le.trans (le_max_right _ _)
    · rcases le_or_gt p.2 (-w) with hge | hlt
      · rw [hB hge, zero_add, abs_of_nonpos hb]; exact le_max_left _ _
      · exact le_trans (by linarith) (le_max_right _ _)
  have hinj : ∀ p ∈ S, ∀ q ∈ S, p.1 + p.2 = q.1 + q.2 → p = q := fun p hp q hq h =>
    eq_of_add_eq_of_riseWindow_sub_eq hw hp.2 hq.2 h
  have hmap : ∀ p ∈ S, p.1 + p.2 ∈ Icc (-r) r := fun p hp =>
    abs_le.1 ((hfacts hp.2).1.trans (mem_closedBall_zero_iff.1 hp.1))
  have hsurj : ∀ u ∈ Icc (-r) r, ∃ p ∈ S, p.1 + p.2 = u := fun u hu => by
    set f : ℝ → ℝ := fun t => riseWindow w ((u + t) / 2) - riseWindow w ((u - t) / 2)
    have hf : Continuous f :=
      (contDiff_riseWindow.continuous.comp (by fun_prop)).sub
        (contDiff_riseWindow.continuous.comp (by fun_prop))
    have h1 : f |u| ≤ 1 / 2 := by
      rcases le_total 0 u with hu0 | hu0
      · simp only [f, abs_of_nonneg hu0, show (u - u) / 2 = 0 by ring, riseWindow_zero]
        linarith [(riseWindow_mem_Icc (w := w) ((u + u) / 2)).2]
      · simp only [f, abs_of_nonpos hu0, show (u + -u) / 2 = 0 by ring, riseWindow_zero]
        linarith [(riseWindow_mem_Icc (w := w) ((u - -u) / 2)).1]
    have h2 : 1 / 2 ≤ f (|u| + 2 * w) := by
      simp only [f]
      rw [riseWindow_of_ge hw (by linarith [neg_abs_le u]),
        riseWindow_of_le hw (by linarith [le_abs_self u])]
      norm_num
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith) hf.continuousOn (mem_Icc.2 ⟨h1, h2⟩)
    refine ⟨((u + t) / 2, (u - t) / 2), ⟨?_, ht⟩, by ring⟩
    refine mem_closedBall_zero_iff.2 ((hfacts (p := ((u + t) / 2, (u - t) / 2)) ht).2.trans ?_)
    exact max_le (by rw [show (u + t) / 2 + (u - t) / 2 = u by ring]; exact abs_le.2 hu) hr.le
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_eq
    ((contDiff_riseWindow.continuous.comp continuous_fst).sub
      (contDiff_riseWindow.continuous.comp continuous_snd)) continuous_const)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let g : S → Icc (-r) r := fun p => ⟨p.1.1 + p.1.2, hmap _ p.2⟩
  have hg : Function.Bijective g := ⟨fun p q h => Subtype.ext
    (hinj _ p.2 _ q.2 (congrArg Subtype.val h)),
    fun u => let ⟨p, hp, h⟩ := hsurj _ u.2; ⟨⟨p, hp⟩, Subtype.ext h⟩⟩
  let e : S ≃ₜ Icc (-r) r := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
    (((continuous_fst.comp continuous_subtype_val).add
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have hiff : ∀ p : S, ‖(p : ℝ × ℝ)‖ < r ↔ ((e p : ℝ)) ∈ Ioo (-r) r := fun p => by
    rw [show ((e p : ℝ)) = p.1.1 + p.1.2 from rfl, mem_Ioo, ← abs_lt]
    exact ⟨fun h => (hfacts p.2.2).1.trans_lt h,
      fun h => (hfacts p.2.2).2.trans_lt (max_lt h hr)⟩
  refine ⟨{
    toFun := fun p => ⟨e ⟨p.1, ball_subset_closedBall p.2.1, p.2.2⟩,
      (hiff ⟨p.1, ball_subset_closedBall p.2.1, p.2.2⟩).1 (mem_ball_zero_iff.1 p.2.1)⟩
    invFun := fun u => ⟨(e.symm ⟨u.1, Ioo_subset_Icc_self u.2⟩).1,
      mem_ball_zero_iff.2 ((hiff _).2 (by rw [e.apply_symm_apply]; exact u.2)),
      (e.symm ⟨u.1, Ioo_subset_Icc_self u.2⟩).2.2⟩
    left_inv := fun p => Subtype.ext (by simp)
    right_inv := fun u => Subtype.ext (by simp)
    continuous_toFun := ((continuous_subtype_val.comp e.continuous).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _ }⟩

end Canon

end
