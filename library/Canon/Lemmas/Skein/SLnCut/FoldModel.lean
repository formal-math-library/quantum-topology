/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.TurnTangle
import Canon.Lemmas.Skein.SLnCut.Turning

/-!
# The two standard positions of a fold at a wall

In coordinates `(x, y, h)` in which the wall is `x = 0` a strand turns back either in front of
the wall, not meeting it, or behind it, crossing it twice at two different heights.  The two
standard curves agree for `2 ≤ |u|`, where they run out along the lines `y = ± 1/2`, `h = 0`.

## Main definitions

* `Skein.SLnCut.foldCap`: the curve turning back in front of the wall.
* `Skein.SLnCut.foldTurn`: the curve turning back behind it, `Skein.SLnCut.turnModel` run through
  at the time `Skein.SLnCut.foldTime`.

## Main results

* `Skein.SLnCut.foldTurn_eq_foldCap`: they agree outside.
* `Skein.SLnCut.foldTurn_injective`, `Skein.SLnCut.foldCap_injective`: they are embedded.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter

noncomputable section

namespace Skein.SLnCut

open WallTangle

/-- The profile is at least `1`. -/
theorem one_le_turnProfile (t : ℝ) : 1 ≤ turnProfile t := by
  rcases le_or_gt t (-1) with h | h
  · rw [turnProfile_of_le h]
    linarith
  rcases le_or_gt 1 t with h' | h'
  · rw [turnProfile_of_ge h']
    linarith
  · exact (turnProfile_mem ⟨h.le, h'.le⟩).1

/-- The profile is even. -/
theorem turnProfile_neg (t : ℝ) : turnProfile (-t) = turnProfile t := by
  rw [turnProfile, turnProfile, show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring,
    WallTangle.smoothTransition_one_sub]
  ring

/-- The derivative of the profile. -/
theorem hasDerivAt_turnProfile (t : ℝ) : HasDerivAt turnProfile
    (2 * (smoothTransition ((t + 1) / 2) - 1 / 2) + t * deriv smoothTransition ((t + 1) / 2))
    t := by
  have h1 : HasDerivAt (fun t : ℝ => smoothTransition ((t + 1) / 2))
      (deriv smoothTransition ((t + 1) / 2) * (1 / 2)) t :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).add_const (1 : ℝ)).div_const 2)
  exact ((((hasDerivAt_id t).const_mul (2 : ℝ)).mul (h1.sub_const (1 / 2))).const_add 1).congr_deriv
    (by simp only [id]; ring)

/-- The transition is above one half on the right. -/
theorem half_lt_smoothTransition_add_one {t : ℝ} (ht : 0 < t) :
    1 / 2 < smoothTransition ((t + 1) / 2) := by
  rcases le_or_gt 1 t with h | h
  · rw [smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rw [← RibbonGraphB.smoothTransition_half]
    exact RibbonGraphB.strictMonoOn_smoothTransition ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)

/-- The transition is centred at one half. -/
theorem sub_half_mul_pos {t : ℝ} (ht : t ≠ 0) :
    0 < t * (smoothTransition ((t + 1) / 2) - 1 / 2) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have := half_lt_smoothTransition_add_one (neg_pos.2 h)
    rw [show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, WallTangle.smoothTransition_one_sub] at this
    exact mul_pos_of_neg_of_neg h (by linarith)
  · exact mul_pos h (sub_pos.2 (half_lt_smoothTransition_add_one h))

/-- The profile grows away from `0`. -/
theorem mul_deriv_turnProfile_pos {t : ℝ} (ht : t ≠ 0) : 0 < t * deriv turnProfile t := by
  rw [(hasDerivAt_turnProfile t).deriv]
  have h1 := sub_half_mul_pos ht
  have h2 : 0 ≤ deriv smoothTransition ((t + 1) / 2) := smoothTransition.monotone.deriv_nonneg
  nlinarith [mul_nonneg (mul_self_nonneg t) h2]

/-- The profile increases strictly on the right of zero. -/
theorem strictMonoOn_turnProfile : StrictMonoOn turnProfile (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_turnProfile.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Ici] at ht
  exact pos_of_mul_pos_right (mul_deriv_turnProfile_pos (ne_of_gt ht)) (le_of_lt ht)

/-- The profile determines the distance from `0`. -/
theorem abs_eq_of_turnProfile_eq {s t : ℝ} (h : turnProfile s = turnProfile t) : |s| = |t| := by
  have habs : ∀ r, turnProfile |r| = turnProfile r := fun r => by
    rcases abs_choice r with e | e <;> rw [e]
    rw [turnProfile_neg]
  exact strictMonoOn_turnProfile.injOn (abs_nonneg s) (abs_nonneg t) (by rw [habs, habs, h])

/-- The time at which the curve turning back behind the wall is run through. -/
def foldTime (u : ℝ) : ℝ :=
  u + 5 / 2 * (2 * smoothTransition ((u + 2) / 4) - 1)

/-- The change of time of the fold is smooth. -/
theorem contDiff_foldTime : ContDiff ℝ ∞ foldTime :=
  contDiff_id.add (contDiff_const.mul ((contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 4))).sub contDiff_const))

/-- The change of time runs at speed at least one. -/
theorem one_le_deriv_foldTime (u : ℝ) : 1 ≤ deriv foldTime u := by
  have h1 : HasDerivAt (fun u : ℝ => smoothTransition ((u + 2) / 4))
      (deriv smoothTransition ((u + 2) / 4) * (1 / 4)) u :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).add_const (2 : ℝ)).div_const 4)
  have h2 : HasDerivAt foldTime
      (1 + 5 / 2 * (2 * (deriv smoothTransition ((u + 2) / 4) * (1 / 4)))) u :=
    (hasDerivAt_id u).add (((h1.const_mul 2).sub_const 1).const_mul (5 / 2))
  rw [h2.deriv]
  have := smoothTransition.monotone.deriv_nonneg (x := (u + 2) / 4)
  linarith

/-- The change of time increases strictly. -/
theorem strictMono_foldTime : StrictMono foldTime :=
  strictMono_of_deriv_pos fun u => one_pos.trans_le (one_le_deriv_foldTime u)

/-- The change of time fixes zero. -/
theorem foldTime_zero : foldTime 0 = 0 := by
  rw [foldTime, show ((0 : ℝ) + 2) / 4 = 1 / 2 by norm_num, RibbonGraphB.smoothTransition_half]
  norm_num

/-- From time `2` on the change of time adds `5 / 2`. -/
theorem foldTime_of_ge {u : ℝ} (hu : 2 ≤ u) : foldTime u = u + 5 / 2 := by
  rw [foldTime, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- Up to time `-2` the change of time subtracts `5 / 2`. -/
theorem foldTime_of_le {u : ℝ} (hu : u ≤ -2) : foldTime u = u - 5 / 2 := by
  rw [foldTime, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The change of time keeps the sign. -/
theorem foldTime_mul_pos {u : ℝ} (hu : u ≠ 0) : 0 < u * foldTime u := by
  rcases lt_or_gt_of_ne hu with h | h
  · exact mul_pos_of_neg_of_neg h (foldTime_zero ▸ strictMono_foldTime h)
  · exact mul_pos h (foldTime_zero ▸ strictMono_foldTime h)

/-- The change of time carries `[-2, 2]` onto `[-9/2, 9/2]`. -/
theorem image_foldTime_Icc : foldTime '' Icc (-2) 2 = Icc (-9 / 2) (9 / 2) := by
  rw [show (-9 / 2 : ℝ) = foldTime (-2) by rw [foldTime_of_le le_rfl]; norm_num,
    show (9 / 2 : ℝ) = foldTime 2 by rw [foldTime_of_ge le_rfl]; norm_num]
  exact (contDiff_foldTime.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (strictMono_foldTime.monotone.monotoneOn _))

/-- The curve turning back behind the wall, crossing it at `t = ± 3/2` at the heights `∓ 1/2`. -/
def turnModel (t : ℝ) : Coords :=
  !₂[turnX t, turnY (-1 / 2) (1 / 2) t,
    1 / 2 * smoothTransition (5 / 2 - 8 * (t + 3 / 2)) * smoothTransition (4 + t) -
      1 / 2 * smoothTransition (5 / 2 - 8 * (3 / 2 - t)) * smoothTransition (4 - t)]

/-- The curve turning back in front of the wall. -/
def foldCap (u : ℝ) : Coords :=
  !₂[-turnProfile u, turnY (-1 / 2) (1 / 2) u, 0]

/-- The curve turning back behind the wall, outside as `Skein.SLnCut.foldCap`. -/
def foldTurn (u : ℝ) : Coords :=
  turnModel (foldTime u)

/-- The first coordinate of the turn. -/
theorem turnModel_zero_apply (t : ℝ) : turnModel t 0 = turnX t := rfl

/-- The height along the turn. -/
theorem turnModel_two_apply (t : ℝ) : turnModel t 2 =
    1 / 2 * smoothTransition (5 / 2 - 8 * (t + 3 / 2)) * smoothTransition (4 + t) -
      1 / 2 * smoothTransition (5 / 2 - 8 * (3 / 2 - t)) * smoothTransition (4 - t) := rfl

/-- The cap stays at minus the profile in the first coordinate. -/
theorem foldCap_zero_apply (u : ℝ) : foldCap u 0 = -turnProfile u := rfl

/-- The cap has height zero. -/
theorem foldCap_two_apply (u : ℝ) : foldCap u 2 = 0 := rfl

/-- The turn is smooth. -/
theorem contDiff_turnModel : ContDiff ℝ ∞ turnModel := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_turnX
  · exact contDiff_turnY _ _
  · exact ((contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.add contDiff_const))))).mul
      (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))).sub
      ((contDiff_const.mul (smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))))).mul
        (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The fold behind the wall is smooth. -/
theorem contDiff_foldTurn : ContDiff ℝ ∞ foldTurn :=
  contDiff_turnModel.comp contDiff_foldTime

/-- The cap is smooth. -/
theorem contDiff_foldCap : ContDiff ℝ ∞ foldCap := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_turnProfile.neg
  · exact contDiff_turnY _ _
  · exact contDiff_const

/-- The position along the wall is odd. -/
theorem turnY_mul_pos {t : ℝ} (ht : t ≠ 0) : 0 < t * turnY (-1 / 2) (1 / 2) t := by
  have := sub_half_mul_pos ht
  rw [turnY]
  linarith

/-- The second coordinate of the turn lies between `-1/2` and `1/2`. -/
theorem abs_turnY_le (t : ℝ) : |turnY (-1 / 2) (1 / 2) t| ≤ 1 / 2 := by
  have h1 := smoothTransition.nonneg ((t + 1) / 2)
  have h2 := smoothTransition.le_one ((t + 1) / 2)
  rw [turnY, abs_le]
  constructor <;> linarith

/-- The second coordinate of the turn does not decrease. -/
theorem deriv_turnY_nonneg (t : ℝ) : 0 ≤ deriv (turnY (-1 / 2) (1 / 2)) t := by
  rw [deriv_turnY]
  have := smoothTransition.monotone.deriv_nonneg (x := (t + 1) / 2)
  linarith

/-- The profile and the second coordinate together determine the time. -/
theorem eq_of_turnX_turnY {s t : ℝ} (hx : turnProfile s = turnProfile t)
    (hy : turnY (-1 / 2) (1 / 2) s = turnY (-1 / 2) (1 / 2) t) : s = t := by
  by_contra hne
  have hs : s = -t := (abs_eq_abs.1 (abs_eq_of_turnProfile_eq hx)).resolve_left hne
  subst hs
  have ht : t ≠ 0 := fun h => hne (by simp [h])
  have h1 := turnY_mul_pos ht
  have h2 := turnY_mul_pos (neg_ne_zero.2 ht)
  rw [hy] at h2
  linarith

/-- The cap is injective. -/
theorem foldCap_injective : Function.Injective foldCap := fun _ _ h =>
  eq_of_turnX_turnY (neg_injective (congrArg (fun v : Coords => v 0) h))
    (congrArg (fun v : Coords => v 1) h)

/-- The fold behind the wall is injective. -/
theorem foldTurn_injective : Function.Injective foldTurn := fun _ _ h => by
  refine strictMono_foldTime.injective (eq_of_turnX_turnY ?_ (congrArg (fun v : Coords => v 1) h))
  have := congrArg (fun v : Coords => v 0) h
  simp only [foldTurn, turnModel_zero_apply, turnX] at this
  linarith

/-- From time one on the cap runs out along the line `y = 1/2`. -/
theorem foldCap_of_ge {u : ℝ} (hu : 1 ≤ u) : foldCap u = !₂[-1 - u, 1 / 2, 0] := by
  ext i
  fin_cases i
  · show -turnProfile u = -1 - u
    rw [turnProfile_of_ge hu]
    ring
  · show turnY (-1 / 2) (1 / 2) u = 1 / 2
    rw [turnY, smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rfl

/-- Up to time minus one the cap runs out along the line `y = -1/2`. -/
theorem foldCap_of_le {u : ℝ} (hu : u ≤ -1) : foldCap u = !₂[u - 1, -1 / 2, 0] := by
  ext i
  fin_cases i
  · show -turnProfile u = u - 1
    rw [turnProfile_of_le hu]
    ring
  · show turnY (-1 / 2) (1 / 2) u = -1 / 2
    rw [turnY, smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · rfl

/-- From time `4/3` on the turn runs straight at `y = 1/2`. -/
theorem turnModel_eq_of_ge {t : ℝ} (ht : 4 / 3 ≤ t) :
    turnModel t = !₂[3 / 2 - t, 1 / 2, -1 / 2 * smoothTransition (4 - t)] := by
  ext i
  fin_cases i
  · show turnX t = 3 / 2 - t
    rw [turnX, turnProfile_of_ge (by linarith)]
    ring
  · show turnY (-1 / 2) (1 / 2) t = 1 / 2
    rw [turnY, smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · show turnModel t 2 = _
    rw [turnModel_two_apply, smoothTransition.zero_of_nonpos (x := 5 / 2 - 8 * (t + 3 / 2))
      (by linarith)]
    rw [smoothTransition.one_of_one_le (x := 5 / 2 - 8 * (3 / 2 - t)) (by linarith)]
    simp
    ring

/-- The height of the turn is odd in the time. -/
theorem turnModel_two_neg (t : ℝ) : turnModel (-t) 2 = -turnModel t 2 := by
  rw [turnModel_two_apply, turnModel_two_apply]
  ring_nf

/-- Up to time `-4/3` the turn runs straight at `y = -1/2`. -/
theorem turnModel_eq_of_le {t : ℝ} (ht : t ≤ -4 / 3) :
    turnModel t = !₂[3 / 2 + t, -1 / 2, 1 / 2 * smoothTransition (4 + t)] := by
  ext i
  fin_cases i
  · show turnX t = 3 / 2 + t
    rw [turnX, turnProfile_of_le (by linarith)]
    ring
  · show turnY (-1 / 2) (1 / 2) t = -1 / 2
    rw [turnY, smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · show turnModel t 2 = _
    have h := congrArg (fun v : Coords => v 2) (turnModel_eq_of_ge (t := -t) (by linarith))
    simp only [turnModel_two_neg] at h
    rw [show (4 : ℝ) - -t = 4 + t by ring] at h
    simp at h
    simp
    linarith

/-- In the middle the curve is the arc turning back at the wall. -/
theorem turnModel_eq_of_abs_le {t : ℝ} (ht : |t| ≤ 3) :
    turnModel t = !₂[turnX t, turnY (-1 / 2) (1 / 2) t, turnH (1 / 2) (-1 / 2) t] := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  ext i
  fin_cases i
  · rfl
  · rfl
  · show turnModel t 2 = turnH (1 / 2) (-1 / 2) t
    rw [turnModel_two_apply, turnH, smoothTransition.one_of_one_le (x := 4 + t) (by linarith),
      smoothTransition.one_of_one_le (x := 4 - t) (by linarith)]
    ring

/-- The two curves agree for `2 ≤ |u|`. -/
theorem foldTurn_eq_foldCap {u : ℝ} (hu : 2 ≤ |u|) : foldTurn u = foldCap u := by
  rcases le_abs.1 hu with h | h
  · rw [foldTurn, foldTime_of_ge h, turnModel_eq_of_ge (by linarith), foldCap_of_ge (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    ext i
    fin_cases i <;> simp
    ring
  · rw [foldTurn, foldTime_of_le (by linarith), turnModel_eq_of_le (by linarith),
      foldCap_of_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
    ext i
    fin_cases i <;> simp
    ring

/-- At nonnegative times the height of the turn is nonpositive. -/
theorem turnModel_two_nonpos {t : ℝ} (ht : 0 ≤ t) : turnModel t 2 ≤ 0 := by
  rw [turnModel_two_apply, smoothTransition.zero_of_nonpos (x := 5 / 2 - 8 * (t + 3 / 2))
    (by linarith)]
  have := mul_nonneg (smoothTransition.nonneg (5 / 2 - 8 * (3 / 2 - t)))
    (smoothTransition.nonneg (4 - t))
  linarith

/-- On the right the height is not positive, and negative at the wall. -/
theorem mul_foldTurn_two_nonpos (u : ℝ) : u * foldTurn u 2 ≤ 0 := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have h1 : foldTime u < 0 := foldTime_zero ▸ strictMono_foldTime h
    have h2 := turnModel_two_nonpos (t := -foldTime u) (by linarith)
    rw [turnModel_two_neg] at h2
    exact mul_nonpos_of_nonpos_of_nonneg h.le (by rw [foldTurn]; linarith)
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos h.le
      (turnModel_two_nonpos (foldTime_zero ▸ strictMono_foldTime h).le)

/-- The fold has height between `-1/2` and `1/2`. -/
theorem abs_foldTurn_two_le (u : ℝ) : |foldTurn u 2| ≤ 1 / 2 := by
  have key : ∀ t : ℝ, 0 ≤ t → |turnModel t 2| ≤ 1 / 2 := fun t ht => by
    rw [abs_of_nonpos (turnModel_two_nonpos ht), turnModel_two_apply,
      smoothTransition.zero_of_nonpos (x := 5 / 2 - 8 * (t + 3 / 2)) (by linarith)]
    have := mul_le_one₀ (smoothTransition.le_one (5 / 2 - 8 * (3 / 2 - t)))
      (smoothTransition.nonneg (4 - t)) (smoothTransition.le_one (4 - t))
    linarith
  rcases le_total 0 (foldTime u) with h | h
  · exact key _ h
  · have := key (-foldTime u) (by linarith)
    rwa [turnModel_two_neg, abs_neg] at this

/-- Where the curve behind the wall meets it. -/
theorem abs_foldTime_of_foldTurn_zero {u : ℝ} (h : foldTurn u 0 = 0) : |foldTime u| = 3 / 2 := by
  rw [foldTurn, turnModel_zero_apply, turnX, sub_eq_zero] at h
  rw [← abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
  refine abs_eq_of_turnProfile_eq ?_
  rw [turnProfile_of_ge (show (1 : ℝ) ≤ 3 / 2 by norm_num)]
  linarith

/-- Where the fold crosses the wall its height has the sign opposite to the time. -/
theorem foldTurn_two_ne_zero {u : ℝ} (h : foldTurn u 0 = 0) : u * foldTurn u 2 < 0 := by
  have ha := abs_foldTime_of_foldTurn_zero h
  rcases abs_cases (foldTime u) with ⟨he, hs⟩ | ⟨he, hs⟩
  · have hu : 0 < u := strictMono_foldTime.lt_iff_lt.1 (by rw [foldTime_zero]; linarith)
    rw [foldTurn, turnModel_eq_of_ge (by linarith), ← he, ha]
    rw [show (4 : ℝ) - 3 / 2 = 5 / 2 by norm_num,
      smoothTransition.one_of_one_le (by norm_num)]
    simp
    linarith
  · have hu : u < 0 := strictMono_foldTime.lt_iff_lt.1 (by rw [foldTime_zero]; linarith)
    rw [foldTurn, turnModel_eq_of_le (by linarith),
      show foldTime u = -(3 / 2) by linarith, show (4 : ℝ) + -(3 / 2) = 5 / 2 by norm_num,
      smoothTransition.one_of_one_le (by norm_num)]
    simp
    linarith

/-- The derivative of the first coordinate of the fold. -/
theorem hasDerivAt_foldTurn_zero (u : ℝ) : HasDerivAt (fun u => foldTurn u 0)
    (-deriv turnProfile (foldTime u) * deriv foldTime u) u :=
  ((hasDerivAt_turnProfile _).const_sub (5 / 2)).congr_deriv
    (by rw [(hasDerivAt_turnProfile (foldTime u)).deriv]) |>.comp u
    (contDiff_foldTime.differentiable (by simp) u).hasDerivAt

/-- Both curves come back to smaller `x` away from `0`. -/
theorem mul_deriv_foldTurn_zero_neg {u : ℝ} (hu : u ≠ 0) :
    u * deriv (fun u => foldTurn u 0) u < 0 := by
  rw [(hasDerivAt_foldTurn_zero u).deriv]
  have hφ := foldTime_mul_pos hu
  have hP := mul_deriv_turnProfile_pos (t := foldTime u) (fun h => by simp [h] at hφ)
  have hd := one_le_deriv_foldTime u
  have h1 : 0 < u * deriv turnProfile (foldTime u) := by
    have h2 := mul_pos hφ hP
    have h3 : 0 < foldTime u * foldTime u := mul_self_pos.2 fun h => by simp [h] at hφ
    have h4 : u * foldTime u * (foldTime u * deriv turnProfile (foldTime u)) =
        foldTime u * foldTime u * (u * deriv turnProfile (foldTime u)) := by ring
    rw [h4] at h2
    exact pos_of_mul_pos_right h2 h3.le
  nlinarith [mul_pos h1 (one_pos.trans_le hd)]

/-- The cap moves away from the wall on both sides of time zero. -/
theorem mul_deriv_foldCap_zero_neg {u : ℝ} (hu : u ≠ 0) :
    u * deriv (fun u => foldCap u 0) u < 0 := by
  have h : deriv (fun u => foldCap u 0) u = -deriv turnProfile u := deriv.fun_neg
  rw [h, mul_neg]
  exact neg_neg_of_pos (mul_deriv_turnProfile_pos hu)

/-- The cap stays at distance at least one in front of the wall. -/
theorem foldCap_zero_le (u : ℝ) : foldCap u 0 ≤ -1 :=
  neg_le_neg (one_le_turnProfile u)

/-- The fold reaches `x = 3/2` at time zero. -/
theorem foldTurn_zero_zero : foldTurn 0 0 = 3 / 2 := by
  rw [foldTurn, foldTime_zero, turnModel_zero_apply, turnX, turnProfile]
  norm_num

end Skein.SLnCut
