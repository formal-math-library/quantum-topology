/-
Coordinates along arcs turning back at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.TurnTangle

/-!
# Coordinates along nested turns at a wall

The nested turns around a point of the wall are the level sets of coordinates `(w, t)`: `w > 0` is
the size of the turn and `t ∈ [-3/2, 3/2]` the time along it.  For the parameter `r = 0` the turns
are parallel to each other at both ends, for `r = 1` they are homothetic.

## Main definitions

* `Skein.WallTangle.uX`, `Skein.WallTangle.uY`: the position in these coordinates.

## Main results

* `Skein.WallTangle.eq_of_uX_eq_of_uY_eq`: the coordinates are injective.
* `Skein.WallTangle.uDet_neg`: their Jacobian does not vanish.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

/-- The position along the wall on the turn of size `1`, from `-1` to `1`. -/
def uY (t : ℝ) : ℝ :=
  turnY (-1) 1 t

/-- The position along the unit turn is the smooth step from `-1` to `1` over the times `[-1, 1]`.
-/
theorem uY_eq (t : ℝ) : uY t = 2 * smoothTransition ((t + 1) / 2) - 1 := by
  rw [uY, turnY]
  ring

/-- The distance from the wall on the unit turn is `3 / 2 - t * uY t`. -/
theorem turnX_eq (t : ℝ) : turnX t = 3 / 2 - t * uY t := by
  rw [turnX, turnProfile, uY_eq]
  ring

/-- The position along the unit turn is a smooth function of the time. -/
theorem contDiff_uY : ContDiff ℝ ∞ uY :=
  contDiff_turnY (-1) 1

/-- The position along the unit turn stays in `[-1, 1]`. -/
theorem uY_mem (t : ℝ) : uY t ∈ Icc (-1 : ℝ) 1 :=
  uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num) ▸ turnY_mem (a := -1) (b := 1) t

/-- The position along the unit turn is odd in the time. -/
theorem uY_neg (t : ℝ) : uY (-t) = -uY t := by
  rw [uY_eq, uY_eq, show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, smoothTransition_one_sub]
  ring

/-- Up to time `-1` the position along the unit turn is `-1`. -/
theorem uY_of_le {t : ℝ} (h : t ≤ -1) : uY t = -1 := by
  rw [uY_eq, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From time `1` on the position along the unit turn is `1`. -/
theorem uY_of_ge {t : ℝ} (h : 1 ≤ t) : uY t = 1 := by
  rw [uY_eq, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- At time `0` the unit turn is at the middle position `0`. -/
theorem uY_zero : uY 0 = 0 := by
  rw [uY_eq, zero_add, RibbonGraphB.smoothTransition_half]
  ring

/-- The position along the unit turn increases weakly with the time. -/
theorem uY_mono {s t : ℝ} (h : s ≤ t) : uY s ≤ uY t := by
  rw [uY_eq, uY_eq]
  linarith [smoothTransition.monotone (show (s + 1) / 2 ≤ (t + 1) / 2 by linarith)]

/-- At positive times the position along the unit turn is positive. -/
theorem uY_pos {t : ℝ} (h : 0 < t) : 0 < uY t := by
  rcases le_total 1 t with h1 | h1
  · rw [uY_of_ge h1]
    exact one_pos
  · have := RibbonGraphB.strictMonoOn_smoothTransition (a := 1 / 2) (b := (t + 1) / 2)
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [RibbonGraphB.smoothTransition_half] at this
    rw [uY_eq]
    linarith

/-- At negative times the position along the unit turn is negative. -/
theorem uY_neg_of_neg {t : ℝ} (h : t < 0) : uY t < 0 := by
  have := uY_pos (neg_pos.2 h)
  rw [uY_neg] at this
  linarith

/-- The unit turn passes the middle position only at time `0`. -/
theorem uY_eq_zero_iff {t : ℝ} : uY t = 0 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ uY_zero⟩
  rcases lt_trichotomy t 0 with h1 | h1 | h1
  exacts [absurd h (uY_neg_of_neg h1).ne, h1, absurd h (uY_pos h1).ne']

/-- The time and the position along the unit turn have the same sign. -/
theorem mul_uY_nonneg (t : ℝ) : 0 ≤ t * uY t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (mul_pos_of_neg_of_neg h (uY_neg_of_neg h)).le
  · simp
  · exact (mul_pos h (uY_pos h)).le

/-- The velocity along the wall of the unit turn is never negative. -/
theorem deriv_uY_nonneg (t : ℝ) : 0 ≤ deriv uY t :=
  Monotone.deriv_nonneg fun _ _ h => uY_mono h

/-- At time `0` the unit turn moves along the wall with positive velocity. -/
theorem deriv_uY_zero_pos : 0 < deriv uY 0 := by
  rw [show uY = turnY (-1) 1 from rfl, deriv_turnY]
  have := RibbonGraphB.deriv_smoothTransition_pos (x := ((0 : ℝ) + 1) / 2)
    ⟨by norm_num, by norm_num⟩
  positivity

/-- The position along the unit turn is differentiable at every time, with derivative `deriv uY`.
-/
theorem hasDerivAt_uY (t : ℝ) : HasDerivAt uY (deriv uY t) t :=
  (contDiff_uY.differentiable (by simp) t).hasDerivAt

/-- The distance from the wall in the coordinates `(w, t)`. -/
def uX (r w t : ℝ) : ℝ :=
  (1 - r + r * w) * turnX t + (1 - r) * w * (1 - uY t ^ 2)

/-- The derivative of `uX` by the time. -/
def uXt (r w t : ℝ) : ℝ :=
  -((1 - r + r * w) * (uY t + t * deriv uY t)) - (1 - r) * w * (2 * uY t * deriv uY t)

/-- The derivative of `uX` by the size. -/
def uXw (r t : ℝ) : ℝ :=
  r * turnX t + (1 - r) * (1 - uY t ^ 2)

/-- The distance from the wall is jointly smooth in the parameter, the size and the time. -/
theorem contDiff_uX : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => uX p.1 p.2.1 p.2.2 := by
  unfold uX
  have h1 := contDiff_uY
  have h2 := contDiff_turnX
  fun_prop

/-- Chain rule for the distance from the wall along a path of sizes and times, for a parameter
that is stationary at the given instant. -/
theorem hasDerivAt_uX {R W : ℝ → ℝ} {r W' t u T' : ℝ} {T : ℝ → ℝ} (hR : R u = r)
    (hR' : HasDerivAt R 0 u) (hW : HasDerivAt W W' u) (hT : HasDerivAt T T' u) (ht : T u = t) :
    HasDerivAt (fun u => uX (R u) (W u) (T u)) (uXt r (W u) t * T' + uXw r t * W') u := by
  subst hR ht
  have hy := (hasDerivAt_uY (T u)).comp u hT
  have hx : HasDerivAt (fun u => turnX (T u))
      (-(T' * uY (T u) + T u * (deriv uY (T u) * T'))) u := by
    have := (hT.mul hy).const_sub (3 / 2 : ℝ)
    exact this.congr_of_eventuallyEq (.of_forall fun u => turnX_eq (T u))
  have h := (((hR'.const_sub 1).add (hR'.mul hW)).mul hx).add
    (((hR'.const_sub 1).mul hW).mul ((hy.pow 2).const_sub (1 : ℝ)))
  exact h.congr_deriv (by simp [uXt, uXw]; ring)

/-- The distance from the wall is even in the time. -/
theorem uX_neg (r w t : ℝ) : uX r w (-t) = uX r w t := by
  rw [uX, uX, turnX_eq, turnX_eq, uY_neg]
  ring

/-- The term `1 - uY t ^ 2` in the distance from the wall is non-negative. -/
theorem one_sub_sq_nonneg (t : ℝ) : 0 ≤ 1 - uY t ^ 2 := by
  obtain ⟨h1, h2⟩ := uY_mem t
  nlinarith

/-- The weight `1 - r + r * w` of the unit turn in `uX` is positive for positive sizes and
parameters in `[0, 1]`. -/
theorem coeff_pos {r w : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w) : 0 < 1 - r + r * w := by
  rcases hr.2.lt_or_eq with h | h
  · nlinarith [hr.1]
  · subst h
    linarith

/-- During the turn, the distance from the wall is non-negative. -/
theorem uX_nonneg {r w t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) : 0 ≤ uX r w t :=
  add_nonneg (mul_nonneg (coeff_pos hr hw).le (turnX_nonneg ht).1)
    (mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hw.le) (one_sub_sq_nonneg t))

/-- Strictly inside the time interval of the turn, the distance from the wall is positive. -/
theorem uX_pos {r w t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (ht : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) : 0 < uX r w t :=
  add_pos_of_pos_of_nonneg (mul_pos (coeff_pos hr hw) (turnX_pos ht))
    (mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hw.le) (one_sub_sq_nonneg t))

/-- For sizes up to `5 / 4` the distance from the wall stays at most `3`. -/
theorem uX_le {r w t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw' : w ≤ 5 / 4)
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) : uX r w t ≤ 3 := by
  obtain ⟨h1, h2⟩ := turnX_nonneg ht
  have h3 := one_sub_sq_nonneg t
  have h4 : 1 - r + r * w ≤ 1 + r / 4 := by nlinarith [hr.1]
  have h5 : (1 - r) * w ≤ (1 - r) * (5 / 4) := mul_le_mul_of_nonneg_left hw' (sub_nonneg.2 hr.2)
  have h6 : (1 - r + r * w) * turnX t ≤ (1 + r / 4) * (3 / 2) :=
    mul_le_mul h4 h2 h1 (by linarith [hr.1])
  have h7 : (1 - r) * w * (1 - uY t ^ 2) ≤ (1 - r) * (5 / 4) * 1 :=
    mul_le_mul h5 (by nlinarith [sq_nonneg (uY t)]) h3 (by nlinarith [hr.2])
  rw [uX]
  linarith [hr.1]

/-- For times with `1 ≤ |t|` the distance from the wall is the weighted distance of the unit turn.
-/
theorem uX_of_abs_ge {r w t : ℝ} (ht : 1 ≤ |t|) :
    uX r w t = (1 - r + r * w) * turnX t := by
  rw [uX, show uY t ^ 2 = 1 by
    rcases le_abs.1 ht with h | h
    · rw [uY_of_ge h]; norm_num
    · rw [uY_of_le (by linarith)]; norm_num]
  ring

/-- Up to time `-1` the unit turn leaves the wall at unit speed: its distance is `t + 3 / 2`. -/
theorem turnX_eq_of_le {t : ℝ} (h : t ≤ -1) : turnX t = t + 3 / 2 := by
  rw [turnX, turnProfile_of_le h]
  ring

/-- From time `1` on the unit turn returns to the wall at unit speed: its distance is `3 / 2 - t`.
-/
theorem turnX_eq_of_ge {t : ℝ} (h : 1 ≤ t) : turnX t = 3 / 2 - t := by
  rw [turnX, turnProfile_of_ge h]
  ring

/-- Two points with the same coordinates coincide if the later time is negative, the auxiliary
case of the injectivity of `(uX, uY)`. -/
private theorem eq_aux {r w w' t t' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (ht' : t' ∈ Icc (-3 / 2 : ℝ) (3 / 2)) (hle : t ≤ t')
    (hneg : t' < 0) (hx : uX r w t = uX r w' t') (hy : w * uY t = w' * uY t') :
    w = w' ∧ t = t' := by
  have hY' := uY_neg_of_neg hneg
  have hY := uY_mono hle
  rcases hle.lt_or_eq with hlt | rfl
  swap
  · exact ⟨mul_right_cancel₀ hY'.ne hy, rfl⟩
  exfalso
  have hww : w ≤ w' := by
    by_contra h
    nlinarith [mul_lt_mul_of_neg_right (not_le.1 h) hY']
  have hX : turnX t < turnX t' := by
    rw [turnX_eq, turnX_eq]
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hlt) hY',
      mul_nonneg_of_nonpos_of_nonpos (hlt.trans hneg).le (sub_nonpos.2 hY)]
  have hK : 1 - uY t ^ 2 ≤ 1 - uY t' ^ 2 := by nlinarith
  have h1 : (1 - r + r * w) * turnX t < (1 - r + r * w') * turnX t' :=
    (mul_lt_mul_of_pos_left hX (coeff_pos hr hw)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith [hr.1]) (turnX_nonneg ht').1)
  have h2 : (1 - r) * w * (1 - uY t ^ 2) ≤ (1 - r) * w' * (1 - uY t' ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hww (sub_nonneg.2 hr.2)) hK (one_sub_sq_nonneg t)
      (mul_nonneg (sub_nonneg.2 hr.2) (hw.le.trans hww))
  rw [uX, uX] at hx
  linarith

/-- **The coordinates are injective.** -/
theorem eq_of_uX_eq_of_uY_eq {r w w' t t' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (hw' : 0 < w') (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) (ht' : t' ∈ Icc (-3 / 2 : ℝ) (3 / 2))
    (hx : uX r w t = uX r w' t') (hy : w * uY t = w' * uY t') : w = w' ∧ t = t' := by
  have hm : ∀ {s : ℝ}, s ∈ Icc (-3 / 2 : ℝ) (3 / 2) → -s ∈ Icc (-3 / 2 : ℝ) (3 / 2) :=
    fun {s} hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rcases lt_trichotomy t 0 with h | h | h
  · have h' : t' < 0 := by
      by_contra hc
      have h1 := mul_neg_of_pos_of_neg hw (uY_neg_of_neg h)
      have h2 : 0 ≤ w' * uY t' := mul_nonneg hw'.le (by
        rcases (not_lt.1 hc).lt_or_eq with h3 | h3
        exacts [(uY_pos h3).le, h3 ▸ uY_zero.ge])
      linarith
    rcases le_total t t' with hle | hle
    · exact eq_aux hr hw ht' hle h' hx hy
    · exact (eq_aux hr hw' ht hle h hx.symm hy.symm).imp Eq.symm Eq.symm
  · subst h
    rw [uY_zero, mul_zero, eq_comm, mul_eq_zero, uY_eq_zero_iff, or_iff_right hw'.ne'] at hy
    subst hy
    refine ⟨?_, rfl⟩
    simp only [uX, turnX_eq, uY_zero] at hx
    have h3 : (r * (3 / 2) + (1 - r)) * (w - w') = 0 := by linear_combination hx
    rcases mul_eq_zero.1 h3 with h4 | h4
    · nlinarith [hr.1, hr.2]
    · linarith
  · have h' : 0 < t' := by
      by_contra hc
      have h1 := mul_pos hw (uY_pos h)
      have h2 : w' * uY t' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw'.le (by
        rcases (not_lt.1 hc).lt_or_eq with h3 | h3
        exacts [(uY_neg_of_neg h3).le, h3.symm ▸ uY_zero.le])
      linarith
    rw [← uX_neg r w, ← uX_neg r w'] at hx
    have hy' : w * uY (-t) = w' * uY (-t') := by rw [uY_neg, uY_neg]; linarith
    rcases le_total t t' with hle | hle
    · obtain ⟨e1, e2⟩ := eq_aux hr hw' (hm ht) (neg_le_neg hle) (neg_lt_zero.2 h)
        hx.symm hy'.symm
      exact ⟨e1.symm, (neg_inj.1 e2).symm⟩
    · obtain ⟨e1, e2⟩ := eq_aux hr hw (hm ht') (neg_le_neg hle) (neg_lt_zero.2 h') hx hy'
      exact ⟨e1, neg_inj.1 e2⟩

/-- **The Jacobian of the coordinates does not vanish.** -/
theorem uDet_neg {r w t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) :
    uXt r w t * uY t - uXw r t * (w * deriv uY t) < 0 := by
  have hA := coeff_pos hr hw
  have hd := deriv_uY_nonneg t
  have htY := mul_uY_nonneg t
  have hxw : 0 ≤ uXw r t := add_nonneg (mul_nonneg hr.1 (turnX_nonneg ht).1)
    (mul_nonneg (sub_nonneg.2 hr.2) (one_sub_sq_nonneg t))
  have hB : 0 ≤ (1 - r) * w := mul_nonneg (sub_nonneg.2 hr.2) hw.le
  have e : uXt r w t * uY t = -((1 - r + r * w) * uY t ^ 2) -
      (1 - r + r * w) * (t * uY t) * deriv uY t -
      2 * ((1 - r) * w) * uY t ^ 2 * deriv uY t := by
    rw [uXt]
    ring
  rcases eq_or_ne t 0 with rfl | hne
  · have h0 : 0 < uXw r 0 := by
      rw [uXw, turnX_eq, uY_zero]
      rcases hr.1.lt_or_eq with h | h
      · nlinarith [hr.2]
      · rw [← h]; norm_num
    rw [uY_zero, mul_zero, zero_sub, neg_lt_zero]
    exact mul_pos h0 (mul_pos hw deriv_uY_zero_pos)
  · have hY : 0 < uY t ^ 2 := by
      have := mt uY_eq_zero_iff.1 hne
      positivity
    nlinarith [mul_pos hA hY, mul_nonneg (mul_nonneg hA.le htY) hd,
      mul_nonneg (mul_nonneg hB hY.le) hd, mul_nonneg hxw (mul_nonneg hw.le hd)]

end WallTangle

end Skein
