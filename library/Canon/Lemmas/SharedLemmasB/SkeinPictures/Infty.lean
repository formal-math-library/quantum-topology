/-
The standard smoothing with two straight bands moved onto the straight ribbons.
-/
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Crossing

/-!
# The `∞`-smoothing of the smooth pictures and the straight ribbons

In the plane of the `∞`-smoothing let `s = x + y` and `q = y - x`.  The smoothing consists of the
points with `| |s| - smoothAbs q | ≤ 1 / 2`; a move along the lines of constant `q` straightens it
to the points with `| |s| - max 2 |q| | ≤ 1 / 2`, which for `|q| ≤ 2` are two straight bands.

## Main results

* `SharedLemmasB.SkeinPictures.exists_infty_move`: the straightening.
-/

open Set Skein

noncomputable section

namespace SharedLemmasB.SkeinPictures

/-- The rounded absolute value on `[-2, 2]`. -/
theorem smoothAbs_le_two {q : ℝ} (hq : |q| ≤ 2) : smoothAbs q ≤ 2 ∧ smoothAbs q + |q| ≤ 4 := by
  rcases le_or_gt (3 / 2) |q| with h | h
  · rw [smoothAbs_eq_abs_of_le h]
    exact ⟨hq, by linarith⟩
  · have h1 := smoothAbs_mul_self q
    have h2 := Real.smoothTransition.le_one (2 - q * q)
    have h3 := smoothAbs_pos q
    have h4 : q * q ≤ 9 / 4 := by
      rw [← abs_mul_abs_self]
      nlinarith [abs_nonneg q]
    have h5 : smoothAbs q ≤ 2 := by nlinarith
    exact ⟨h5, by linarith⟩

/-- The distance by which the bands of the smoothing are too near to the line `s = 0`. -/
def gap (q : ℝ) : ℝ := max 2 |q| - smoothAbs q

theorem gap_mem (q : ℝ) : gap q ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt 2 |q| with h | h
  · rw [gap, max_eq_right h, smoothAbs_eq_abs_of_le (by linarith), sub_self]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [gap, max_eq_left h.le]
    have := (smoothAbs_le_two h.le).1
    have := one_le_smoothAbs q
    exact ⟨by linarith, by linarith⟩

theorem gap_eq_zero {q : ℝ} (h : 2 ≤ |q|) : gap q = 0 := by
  rw [gap, max_eq_right h, smoothAbs_eq_abs_of_le (by linarith), sub_self]

/-- The part of the distance that is applied at `s`: all of it on the band around `c`. -/
def plateau (c s : ℝ) : ℝ := max 0 (min 1 (min (2 * s) (2 / 3 * (c + 2 - s))))

theorem plateau_eq_one {c s : ℝ} (hc : 1 ≤ c) (h : |s - c| ≤ 1 / 2) : plateau c s = 1 := by
  have := abs_le.1 h
  rw [plateau, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem plateau_eq_zero {c s : ℝ} (h : s ≤ 0) : plateau c s = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))

theorem plateau_sub_le (c s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    plateau c s - 2 / 3 * t ≤ plateau c (s + t) := by
  rw [plateau, sub_le_iff_le_add]
  refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
  rw [← sub_le_iff_le_add]
  refine le_trans (le_min ?_ (le_min ?_ ?_)) (le_max_right _ _)
  · linarith [min_le_left 1 (min (2 * s) (2 / 3 * (c + 2 - s)))]
  · linarith [(min_le_right 1 (min (2 * s) (2 / 3 * (c + 2 - s)))).trans (min_le_left _ _)]
  · linarith [(min_le_right 1 (min (2 * s) (2 / 3 * (c + 2 - s)))).trans (min_le_right _ _)]

/-- The amount by which the points are pushed away from the line `s = 0`. -/
def spread (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  tent (p 2) * gap (p 1 - p 0) * plateau (smoothAbs (p 1 - p 0)) (p 0 + p 1)

/-- The direction of growing `s`. -/
def along : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 1 / 2, 0]

theorem continuous_spread : Continuous spread := by
  have hh : Continuous smoothAbs := contDiff_smoothAbs.continuous
  unfold spread gap plateau tent
  fun_prop

/-- Pushing one of the bands away. -/
theorem isMoveIn_spread : IsMoveIn standardBall fun p => p + spread p • along := by
  refine isMoveIn_push isCompact_ball continuous_spread (fun p hp => ?_) fun p t ht => ?_
  · by_contra h
    have hne := mul_ne_zero_iff.1 h
    have hne' := mul_ne_zero_iff.1 hne.1
    have h2 : |p 2| < 1 := by
      by_contra hv
      exact hne'.1 (max_eq_left (by linarith))
    have hq : |p 1 - p 0| < 2 := by
      by_contra hv
      exact hne'.2 (gap_eq_zero (by linarith))
    have hs0 : 0 < p 0 + p 1 := by
      by_contra hv
      exact hne.2 (plateau_eq_zero (by linarith))
    have hs1 : p 0 + p 1 < smoothAbs (p 1 - p 0) + 2 := by
      by_contra hv
      exact hne.2 (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))))
    have h4 := (smoothAbs_le_two hq.le).2
    have h5 := le_abs_self (p 1 - p 0)
    have h6 := neg_le_abs (p 1 - p 0)
    have h7 := abs_lt.1 hq
    exact hp (mem_interior_ball (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith))
  · have e0 : (p + t • along) 0 = p 0 + t / 2 := by simp [along]; ring
    have e1 : (p + t • along) 1 = p 1 + t / 2 := by simp [along]; ring
    have e2 : (p + t • along) 2 = p 2 := by simp [along]
    simp only [spread, e0, e1, e2]
    rw [show p 1 + t / 2 - (p 0 + t / 2) = p 1 - p 0 by ring,
      show p 0 + t / 2 + (p 1 + t / 2) = p 0 + p 1 + t by ring]
    have h1 := tent_mem (p 2)
    have h2 := gap_mem (p 1 - p 0)
    have h3 : tent (p 2) * gap (p 1 - p 0) ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
    have h4 := mul_le_mul_of_nonneg_left
      (plateau_sub_le (smoothAbs (p 1 - p 0)) (p 0 + p 1) ht.le) (mul_nonneg h1.1 h2.1)
    nlinarith

/-- **The straightening of the `∞`-smoothing.** -/
theorem exists_infty_move : ∃ f, IsMoveIn standardBall f ∧
    f '' inftySmoothing = {p | p 2 = 0 ∧ |(|p 0 + p 1|) - max 2 (|p 1 - p 0|)| ≤ 1 / 2} ∧
    ∀ p : EuclideanSpace ℝ (Fin 3), 2 ≤ |p 1 - p 0| → f p = p := by
  obtain ⟨f, hf, h0, hc⟩ := isMoveIn_spread.exists_double (e := turn) (c := fun p => p 0 + p 1)
    turn_turn turn_preimage_ball turn_add fun p hp => by
      rw [spread, plateau_eq_zero hp, mul_zero, zero_smul, add_zero]
  have hG : ∀ p : EuclideanSpace ℝ (Fin 3), p + spread p • along =
      !₂[p 0 + spread p / 2, p 1 + spread p / 2, p 2] := fun p => by
    ext k
    fin_cases k <;> simp [along] <;> ring
  have hm : ∀ q : ℝ, max 2 |q| = smoothAbs q + gap q := fun q => by rw [gap]; ring
  have hband : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
      |(p 0 + p 1) - smoothAbs (p 1 - p 0)| ≤ 1 / 2 → spread p = gap (p 1 - p 0) := fun p h2 h => by
    rw [spread, plateau_eq_one (one_le_smoothAbs _) h, h2, show tent 0 = 1 by simp [tent], one_mul,
      mul_one]
  refine ⟨f, hf, image_eq_of_comm (e := turn) turn_turn hc (C := {p | 0 ≤ p 0 + p 1})
    (fun p hp => ⟨hp.1, by rw [turn_add, turn_sub, abs_neg, smoothAbs_neg]; exact hp.2⟩)
    (fun p hp => ⟨hp.1, by rw [turn_add, turn_sub, abs_neg, abs_neg]; exact hp.2⟩)
    (fun p => (le_total 0 (p 0 + p 1)).imp id fun h =>
      (neg_nonneg.2 h).trans_eq (turn_add p).symm) ?_,
    fun p hp => ?_⟩
  · ext p
    constructor
    · rintro ⟨p, ⟨⟨h2, h⟩, h3⟩, rfl⟩
      have hg := (gap_mem (p 1 - p 0)).1
      replace h3 : 0 ≤ p 0 + p 1 := h3
      rw [abs_of_nonneg h3] at h
      rw [h0 p h3, hG, hband p h2 h]
      simp only [mem_inter_iff, mem_ofPred_eq, Matrix.cons_val]
      rw [add_sub_add_right_eq_sub, hm, ← add_add_add_comm, add_halves,
        abs_of_nonneg (add_nonneg h3 hg), add_sub_add_right_eq_sub]
      exact ⟨⟨h2, h⟩, add_nonneg h3 hg⟩
    · rintro ⟨⟨h2, h⟩, h3⟩
      have hg := gap_mem (p 1 - p 0)
      replace h3 : 0 ≤ p 0 + p 1 := h3
      rw [abs_of_nonneg h3] at h
      have h4 := (abs_le.1 h).1
      have h5 := le_max_left 2 |p 1 - p 0|
      let q : EuclideanSpace ℝ (Fin 3) :=
        !₂[p 0 - gap (p 1 - p 0) / 2, p 1 - gap (p 1 - p 0) / 2, 0]
      have hq : q 1 - q 0 = p 1 - p 0 := sub_sub_sub_cancel_right _ _ _
      have hq' : q 0 + q 1 = p 0 + p 1 - gap (p 1 - p 0) := by
        change p 0 - gap (p 1 - p 0) / 2 + (p 1 - gap (p 1 - p 0) / 2) = _
        ring
      have h6 : 0 ≤ q 0 + q 1 := by linarith [hg.2]
      have h7 : |q 0 + q 1 - smoothAbs (q 1 - q 0)| ≤ 1 / 2 := by
        rwa [hq, hq', sub_sub, add_comm (gap _), ← hm]
      refine ⟨q, ⟨⟨rfl, by rwa [abs_of_nonneg h6]⟩, h6⟩, ?_⟩
      rw [h0 q h6, hG, hband q rfl h7, hq]
      ext k
      fin_cases k <;> simp [q, h2]
  · have hfix : ∀ p : EuclideanSpace ℝ (Fin 3), 2 ≤ |p 1 - p 0| → 0 ≤ p 0 + p 1 → f p = p :=
      fun p hp h => by
        rw [h0 p h, spread, gap_eq_zero hp, mul_zero, zero_mul, zero_smul, add_zero]
    rcases le_total 0 (p 0 + p 1) with h | h
    · exact hfix p hp h
    · rw [← turn_turn p, hc, hfix (turn p) (by rwa [turn_sub, abs_neg])
        (by rw [turn_add]; linarith)]

end SharedLemmasB.SkeinPictures

end
