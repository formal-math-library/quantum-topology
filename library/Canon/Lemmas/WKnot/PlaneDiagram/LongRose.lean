import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A long rose

A smooth curve in the plane which is the real line far out and runs through the origin once for
each half integer between `0` and `n + 1 / 2`, each time on another line, with directions that
alternate.  It has no other self-intersection.

## Main definitions

* `WKnot.LongRose.radius`, `WKnot.LongRose.turn`: the signed distance from the origin and the line
  through the origin on which the point lies.

## Main results

* `WKnot.LongRose.radius_eq_zero_iff`: the passages through the origin.
* `WKnot.LongRose.eq_of_eq`: there are no other self-intersections.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace WKnot.LongRose

variable (n : ℕ)

/-- The number in the unit interval that tells the line through the origin. -/
def turn (t : ℝ) : ℝ := smoothTransition ((t + 3 / 8) / (n + 5 / 4))

/-- The signed distance from the origin. -/
def radius (t : ℝ) : ℝ :=
  (1 - smoothTransition (-8 * t - 1) - smoothTransition (8 * (t - n) - 5)) * sin (2 * π * t) +
    (smoothTransition (-8 * t - 1) - smoothTransition (8 * (t - n) - 5)) * t

/-- The line turns smoothly. -/
theorem contDiff_turn : ContDiff ℝ ∞ (turn n) := by
  unfold turn
  fun_prop

/-- The radius is smooth. -/
theorem contDiff_radius : ContDiff ℝ ∞ (radius n) := by
  unfold radius
  fun_prop

variable {n} {t : ℝ}

/-- Far out on the left the curve is the real line. -/
theorem radius_of_le (h : t ≤ -1 / 4) : radius n t = t := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [radius, smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos
    (by linarith)]
  ring

/-- Far out on the right the curve is the real line, seen from the other side. -/
theorem radius_of_ge (h : n + 3 / 4 ≤ t) : radius n t = -t := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [radius, smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le
    (by linarith)]
  ring

/-- In between the radius is a sine. -/
theorem radius_of_mem (h : t ∈ Icc (-1 / 8) (n + 5 / 8 : ℝ)) : radius n t = sin (2 * π * t) := by
  rw [radius, smoothTransition.zero_of_nonpos (by linarith [h.1]), smoothTransition.zero_of_nonpos
    (by linarith [h.2])]
  ring

/-- In front of the passages through the origin the radius is negative. -/
theorem radius_neg_of_neg (h : t < 0) : radius n t < 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases le_or_gt t (-1 / 4) with h1 | h1
  · rwa [radius_of_le h1]
  · rw [radius, smoothTransition.zero_of_nonpos (x := 8 * (t - n) - 5) (by linarith), sub_zero,
      sub_zero]
    refine convex_Iio (0 : ℝ) (mem_Iio.2 (sin_neg_of_neg_of_neg_pi_lt ?_ ?_)) (mem_Iio.2 h)
      (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel _ _)
    · nlinarith [pi_pos]
    · nlinarith [pi_pos]

/-- Behind the passages through the origin the radius is negative. -/
theorem radius_neg_of_lt (h : n + 1 / 2 < t) : radius n t < 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases le_or_gt (n + 3 / 4 : ℝ) t with h1 | h1
  · rw [radius_of_ge h1]
    linarith
  · rw [radius, smoothTransition.zero_of_nonpos (x := -8 * t - 1) (by linarith), sub_zero,
      zero_sub, neg_mul, ← mul_neg]
    have h2 : sin (2 * π * t) = sin (2 * π * (t - (n + 1))) := by
      rw [show 2 * π * (t - (n + 1)) = 2 * π * t - ((n + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
        sin_sub_nat_mul_two_pi]
    refine convex_Iio (0 : ℝ) (mem_Iio.2 ?_) (mem_Iio.2 (neg_neg_of_pos (by linarith)))
      (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel _ _)
    rw [h2]
    apply sin_neg_of_neg_of_neg_pi_lt
    · nlinarith [pi_pos]
    · nlinarith [pi_pos]

/-- The curve runs through the origin at the half integers between `0` and `n + 1 / 2`. -/
theorem radius_eq_zero_iff : radius n t = 0 ↔ ∃ k : ℕ, k < 2 * n + 2 ∧ t = k / 2 := by
  constructor
  · intro h
    have h0 : 0 ≤ t := not_lt.1 fun h1 => (radius_neg_of_neg h1).ne h
    have h1 : t ≤ n + 1 / 2 := not_lt.1 fun h1 => (radius_neg_of_lt h1).ne h
    rw [radius_of_mem ⟨by linarith, by linarith⟩, sin_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    have h2 : t = m / 2 := by
      have h3 : (m : ℝ) = 2 * t := mul_right_cancel₀ pi_ne_zero (by linarith)
      rw [h3]
      ring
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := m) (by
      have : (0 : ℝ) ≤ m := by linarith
      exact_mod_cast this)
    refine ⟨k, ?_, by simpa using h2⟩
    have h3 : (k : ℝ) < 2 * n + 2 := by
      have : ((k : ℤ) : ℝ) = k := by simp
      linarith
    exact_mod_cast h3
  · rintro ⟨k, hk, rfl⟩
    have h1 : (k : ℝ) ≤ 2 * n + 1 := by exact_mod_cast Nat.le_of_lt_succ hk
    have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [radius_of_mem ⟨by linarith, by linarith⟩, show 2 * π * (k / 2) = k * π by ring,
      sin_nat_mul_pi]

/-- The directions of the passages through the origin alternate. -/
theorem hasDerivAt_radius {k : ℕ} (hk : k < 2 * n + 2) :
    HasDerivAt (radius n) (2 * π * (-1) ^ k) (k / 2) := by
  have h1 : (k : ℝ) ≤ 2 * n + 1 := by exact_mod_cast Nat.le_of_lt_succ hk
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h2 : HasDerivAt (fun t => sin (2 * π * t)) (2 * π * (-1) ^ k) (k / 2) := by
    have h3 := ((hasDerivAt_id ((k : ℝ) / 2)).const_mul (2 * π)).sin
    simp only [id_eq, mul_one] at h3
    rwa [show 2 * π * (k / 2) = k * π by ring, cos_nat_mul_pi, mul_comm ((-1 : ℝ) ^ k)] at h3
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show (-1 / 8 : ℝ) < k / 2 by linarith)
    (show (k / 2 : ℝ) < n + 5 / 8 by linarith)] with t ht
  exact radius_of_mem ht

/-- The line turns, or the curve moves along it. -/
theorem mul_deriv_turn_ne_zero_or (t : ℝ) :
    radius n t * deriv (turn n) t ≠ 0 ∨ deriv (radius n) t ≠ 0 := by
  have hn : (0 : ℝ) < n + 5 / 4 := by positivity
  by_cases h : radius n t = 0
  · obtain ⟨k, hk, rfl⟩ := radius_eq_zero_iff.1 h
    right
    rw [(hasDerivAt_radius hk).deriv]
    exact mul_ne_zero two_pi_pos.ne' (pow_ne_zero _ (by norm_num))
  rcases le_or_gt t (-3 / 8) with h1 | h1
  · right
    have h2 : radius n =ᶠ[𝓝 t] fun t => t := by
      filter_upwards [Iio_mem_nhds (show t < -1 / 4 by linarith)] with t ht
      exact radius_of_le ht.le
    simp [h2.deriv_eq]
  rcases le_or_gt (n + 7 / 8 : ℝ) t with h2 | h2
  · right
    have h3 : radius n =ᶠ[𝓝 t] fun t => -t := by
      filter_upwards [Ioi_mem_nhds (show (n + 3 / 4 : ℝ) < t by linarith)] with t ht
      exact radius_of_ge ht.le
    simp [h3.deriv_eq]
  · left
    refine mul_ne_zero h ?_
    have h3 : HasDerivAt (fun t : ℝ => (t + 3 / 8) / (n + 5 / 4)) (1 / (n + 5 / 4)) t :=
      ((hasDerivAt_id t).add_const _).div_const _
    have h4 := (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((t + 3 / 8) / (n + 5 / 4))
    have h5 : HasDerivAt (turn n) _ t := h4.hasDerivAt.comp t h3
    rw [h5.deriv]
    refine mul_ne_zero (deriv_smoothTransition_pos (div_pos (by linarith) hn) ?_).ne'
      (one_div_ne_zero hn.ne')
    rw [div_lt_one hn]
    linarith

/-- Where the line is the first one again, the curve is the real line. -/
theorem radius_mul_of_turn (h : turn n t = 0 ∨ turn n t = 1) :
    radius n t * (1 - 2 * turn n t) = t := by
  have hn : (0 : ℝ) < n + 5 / 4 := by positivity
  rcases h with h | h
  · have h1 : t ≤ -3 / 8 := by
      have := smoothTransition.zero_iff_nonpos.1 h
      rw [div_nonpos_iff] at this
      rcases this with h2 | h2 <;> linarith
    rw [h, radius_of_le (by linarith)]
    ring
  · have h1 : n + 7 / 8 ≤ t := by
      have := smoothTransition.eq_one_iff_one_le.1 h
      rw [one_le_div hn] at this
      linarith
    rw [h, radius_of_ge (by linarith)]
    ring

/-- Different parameters lie on different lines, except on the real line. -/
theorem eq_of_turn_eq {t' : ℝ} (h : turn n t = turn n t') (h0 : turn n t ≠ 0) (h1 : turn n t ≠ 1) :
    t = t' := by
  have hn : (0 : ℝ) < n + 5 / 4 := by positivity
  have hmono : StrictMonoOn smoothTransition (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) smoothTransition.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact deriv_smoothTransition_pos hx.1 hx.2
  have key (s : ℝ) (h0 : turn n s ≠ 0) (h1 : turn n s ≠ 1) :
      (s + 3 / 8) / (n + 5 / 4) ∈ Icc (0 : ℝ) 1 :=
    ⟨(not_le.1 fun h => h0 (smoothTransition.zero_of_nonpos h)).le,
      (not_le.1 fun h => h1 (smoothTransition.one_of_one_le h)).le⟩
  have h2 := hmono.injOn (key t h0 h1) (key t' (h ▸ h0) (h ▸ h1)) h
  rw [div_left_inj' hn.ne'] at h2
  linarith

/-- On the left the line does not turn. -/
theorem turn_of_le (h : t ≤ -3 / 8) : turn n t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

/-- On the right the line has made half a turn. -/
theorem turn_of_ge (h : n + 7 / 8 ≤ t) : turn n t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))

/-- The line turns from one passage through the origin to the next. -/
theorem turn_lt {k k' : ℕ} (h : k < k') (hk' : k' < 2 * n + 2) :
    0 < turn n (k / 2) ∧ turn n (k / 2) < turn n (k' / 2) ∧ turn n (k' / 2) < 1 := by
  have hn : (0 : ℝ) < n + 5 / 4 := by positivity
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : (k : ℝ) < k' := by exact_mod_cast h
  have h2 : (k' : ℝ) ≤ 2 * n + 1 := by exact_mod_cast Nat.le_of_lt_succ hk'
  have h3 : 0 < turn n (k / 2) := smoothTransition.pos_of_pos (div_pos (by linarith) hn)
  have h4 : turn n (k' / 2) < 1 :=
    smoothTransition.lt_one_of_lt_one ((div_lt_one hn).2 (by linarith))
  have h5 : turn n (k / 2) ≤ turn n (k' / 2) :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hn.le)
  refine ⟨h3, h5.lt_of_ne fun h6 => ?_, h4⟩
  have h7 := eq_of_turn_eq h6 h3.ne' (h5.trans_lt h4).ne
  linarith

/-- The curve meets itself only in the origin. -/
theorem eq_of_eq {t' : ℝ} (h0 : radius n t ≠ 0)
    (h : radius n t * (1 - 2 * turn n t) = radius n t' * (1 - 2 * turn n t'))
    (h' : radius n t * (turn n t * (1 - turn n t)) =
      radius n t' * (turn n t' * (1 - turn n t'))) : t = t' := by
  have hs := smoothTransition.nonneg ((t + 3 / 8) / (n + 5 / 4))
  have hs' := smoothTransition.nonneg ((t' + 3 / 8) / (n + 5 / 4))
  have hs1 := smoothTransition.le_one ((t + 3 / 8) / (n + 5 / 4))
  have hs1' := smoothTransition.le_one ((t' + 3 / 8) / (n + 5 / 4))
  change 0 ≤ turn n t at hs
  change 0 ≤ turn n t' at hs'
  change turn n t ≤ 1 at hs1
  change turn n t' ≤ 1 at hs1'
  by_cases h1 : turn n t = 0 ∨ turn n t = 1
  · have h2 : radius n t' * (turn n t' * (1 - turn n t')) = 0 := by
      rw [← h']
      rcases h1 with h1 | h1 <;> simp [h1]
    have h3 : radius n t' ≠ 0 := by
      intro h3
      rw [h3, zero_mul] at h
      rcases h1 with h1 | h1 <;> rw [h1] at h <;> exact h0 (by linarith)
    have h4 : turn n t' = 0 ∨ turn n t' = 1 := by
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3) with h4 | h4
      exacts [Or.inl h4, Or.inr (by linarith)]
    rwa [radius_mul_of_turn h1, radius_mul_of_turn h4] at h
  · rw [not_or] at h1
    have h2 : radius n t * (turn n t * (1 - turn n t)) ≠ 0 :=
      mul_ne_zero h0 (mul_ne_zero h1.1 (sub_ne_zero.2 (Ne.symm h1.2)))
    have h3 : radius n t' ≠ 0 := fun h3 => h2 (by rw [h', h3, zero_mul])
    have h4 : radius n t * radius n t' * ((turn n t' - turn n t) *
        ((1 - turn n t) * (1 - turn n t') + turn n t * turn n t')) = 0 := by
      linear_combination (radius n t' * (turn n t' * (1 - turn n t'))) * h -
        (radius n t' * (1 - 2 * turn n t')) * h'
    have h5 : 0 < turn n t := hs.lt_of_ne' h1.1
    have h6 : turn n t < 1 := hs1.lt_of_ne h1.2
    have h7 : 0 < (1 - turn n t) * (1 - turn n t') + turn n t * turn n t' := by
      rcases hs'.eq_or_lt with h7 | h7
      · rw [← h7]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos h5 h7)
    have h8 := (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero h0 h3))).resolve_right
      h7.ne'
    exact eq_of_turn_eq (sub_eq_zero.1 h8).symm h1.1 h1.2

end WKnot.LongRose
