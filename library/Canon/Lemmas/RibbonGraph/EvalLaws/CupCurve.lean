/-
The profile of a cup: a smooth turn between two vertical lines whose lowest part is a graph over
the horizontal axis.
-/
import Canon.Lemmas.RibbonGraph.Tail.Planar

/-!
# The profile of a cup

A cup between two vertical lines at the distance `2 * w` is run by a time `θ`: its horizontal
position, measured from the middle, is `cupShift d w θ` and its height above its lowest point is
`cupRise d θ`. Before the time `-d` the cup runs down the left line at unit speed and after the
time `d` it runs up the right line at unit speed; for `|θ| ≤ d / 2` its horizontal position is
`θ` itself, so that the lowest part of the cup is the graph of `cupRise d`.

## Main definitions

* `RibbonGraphB.cupShift`, `RibbonGraphB.cupRise`: the horizontal position and the height of the
  cup.

## Main results

* `RibbonGraphB.monotone_cupShift`, `RibbonGraphB.cupShift_pos`, `RibbonGraphB.cupShift_neg`:
  the cup moves to the right, and passes the middle at the time `0`.
* `RibbonGraphB.cupRise_lt_of_nonpos`, `RibbonGraphB.cupRise_lt_of_nonneg`: the cup falls before
  the time `0` and rises after it.
* `RibbonGraphB.iteratedDeriv_two_cupRise_zero_pos`: the lowest point is a nondegenerate
  minimum of the height.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The horizontal position of a cup between the lines `-w` and `w` at the time `θ`: the line
`-w` before the time `-d`, the position `θ` for `|θ| ≤ d / 2`, and the line `w` after the
time `d`. -/
def cupShift (d w θ : ℝ) : ℝ :=
  θ + smoothStep (d / 2) d θ * (w - θ) + smoothStep (d / 2) d (-θ) * (-w - θ)

/-- The height of a cup above its lowest point at the time `θ`: it falls at unit speed before
the time `-d` and rises at unit speed after the time `d`. -/
def cupRise (d θ : ℝ) : ℝ :=
  θ * (2 * smoothStep (-d) d θ - 1)

variable {d w θ : ℝ}

/-! ### The horizontal position -/

/-- The horizontal position `cupShift d w` of a cup is a smooth function of the time. -/
theorem contDiff_cupShift (d w : ℝ) : ContDiff ℝ ∞ (cupShift d w) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => smoothStep (d / 2) d θ := contDiff_smoothStep _ _
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => smoothStep (d / 2) d (-θ) :=
    (contDiff_smoothStep _ _).comp contDiff_id.neg
  unfold cupShift
  exact (contDiff_id.add (h1.mul (contDiff_const.sub contDiff_id))).add
    (h2.mul (contDiff_const.sub contDiff_id))

/-- The position of the cup at the opposite time is the opposite position. -/
theorem cupShift_neg_time (d w θ : ℝ) : cupShift d w (-θ) = -cupShift d w θ := by
  simp only [cupShift, neg_neg]
  ring

/-- After the time `0` only the right line pulls. -/
theorem cupShift_of_nonneg (hd : 0 < d) (hθ : 0 ≤ θ) :
    cupShift d w θ = θ + smoothStep (d / 2) d θ * (w - θ) := by
  have h0 : smoothStep (d / 2) d (-θ) = 0 :=
    smoothStep_of_le (by linarith) (by linarith)
  simp only [cupShift, h0, zero_mul, add_zero]

/-- Near the time `0` the position of the cup is the time. -/
theorem cupShift_of_abs_le (hd : 0 < d) (hθ : |θ| ≤ d / 2) : cupShift d w θ = θ := by
  have h := abs_le.1 hθ
  have h0 : smoothStep (d / 2) d θ = 0 := smoothStep_of_le (by linarith) h.2
  have h1 : smoothStep (d / 2) d (-θ) = 0 := smoothStep_of_le (by linarith) (by linarith [h.1])
  simp only [cupShift, h0, h1, zero_mul, add_zero]

/-- After the time `d` the cup is on the right line. -/
theorem cupShift_of_ge (hd : 0 < d) (hθ : d ≤ θ) : cupShift d w θ = w := by
  rw [cupShift_of_nonneg hd (by linarith), smoothStep_of_ge (by linarith) hθ]
  ring

/-- Before the time `-d` the cup is on the left line. -/
theorem cupShift_of_le (hd : 0 < d) (hθ : θ ≤ -d) : cupShift d w θ = -w := by
  have h := cupShift_of_ge (w := w) hd (show d ≤ -θ by linarith)
  rw [cupShift_neg_time] at h
  linarith

/-- At the time `0` the cup is in the middle between its two lines: `cupShift d w 0 = 0`. -/
@[simp] theorem cupShift_zero (d w : ℝ) : cupShift d w 0 = 0 := by
  simp [cupShift]

/-- After the time `0` the cup is on the right of the middle. -/
theorem cupShift_pos (hd : 0 < d) (hw : d ≤ w) (hθ : 0 < θ) : 0 < cupShift d w θ := by
  rw [cupShift_of_nonneg hd hθ.le]
  have h0 := smoothStep_nonneg (d / 2) d θ
  have h1 := smoothStep_le_one (d / 2) d θ
  have e : θ + smoothStep (d / 2) d θ * (w - θ) =
      (1 - smoothStep (d / 2) d θ) * θ + smoothStep (d / 2) d θ * w := by ring
  rw [e]
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    simpa using hθ
  · have : 0 < smoothStep (d / 2) d θ * w := mul_pos h2 (by linarith)
    have : 0 ≤ (1 - smoothStep (d / 2) d θ) * θ := mul_nonneg (by linarith) hθ.le
    linarith

/-- Before the time `0` the cup is on the left of the middle. -/
theorem cupShift_neg (hd : 0 < d) (hw : d ≤ w) (hθ : θ < 0) : cupShift d w θ < 0 := by
  have h := cupShift_pos hd hw (show 0 < -θ by linarith)
  rw [cupShift_neg_time] at h
  linarith

/-- After the time `0` the cup stays on the left of the right line. -/
theorem cupShift_le (hd : 0 < d) (hw : d ≤ w) (θ : ℝ) : cupShift d w θ ≤ w := by
  rcases lt_or_ge θ 0 with hθ | hθ
  · linarith [cupShift_neg hd hw hθ]
  · rcases le_or_gt d θ with h1 | h1
    · rw [cupShift_of_ge hd h1]
    · rw [cupShift_of_nonneg hd hθ]
      have h0 := smoothStep_nonneg (d / 2) d θ
      have h2 := smoothStep_le_one (d / 2) d θ
      nlinarith

/-- The cup stays on the right of the left line. -/
theorem le_cupShift (hd : 0 < d) (hw : d ≤ w) (θ : ℝ) : -w ≤ cupShift d w θ := by
  have h := cupShift_le hd hw (-θ)
  rw [cupShift_neg_time] at h
  linarith

/-- The cup moves to the right. -/
theorem monotone_cupShift (hd : 0 < d) (hw : d ≤ w) : Monotone (cupShift d w) := by
  have key : ∀ θ θ' : ℝ, 0 ≤ θ → θ ≤ θ' → cupShift d w θ ≤ cupShift d w θ' := by
    intro θ θ' h0 hle
    rcases le_or_gt d θ with h1 | h1
    · rw [cupShift_of_ge hd h1, cupShift_of_ge hd (h1.trans hle)]
    · rw [cupShift_of_nonneg hd h0, cupShift_of_nonneg hd (h0.trans hle)]
      have hm := monotone_smoothStep (show d / 2 < d by linarith) hle
      have b1 := smoothStep_le_one (d / 2) d θ'
      have b0 := smoothStep_nonneg (d / 2) d θ
      nlinarith
  intro θ θ' hle
  rcases le_or_gt 0 θ with h0 | h0
  · exact key θ θ' h0 hle
  · rcases le_or_gt θ' 0 with h1 | h1
    · have := key (-θ') (-θ) (by linarith) (by linarith)
      rw [cupShift_neg_time, cupShift_neg_time] at this
      linarith
    · linarith [cupShift_neg hd hw h0, cupShift_pos hd hw h1]

/-- Near the time `0` the cup moves to the right at unit speed. -/
theorem hasDerivAt_cupShift (hd : 0 < d) (w : ℝ) (hθ : |θ| < d / 2) :
    HasDerivAt (cupShift d w) 1 θ := by
  have hev : cupShift d w =ᶠ[𝓝 θ] fun t => t := by
    have hopen : IsOpen {t : ℝ | |t| < d / 2} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hθ] with t ht
    exact cupShift_of_abs_le hd (le_of_lt ht)
  exact (hasDerivAt_id θ).congr_of_eventuallyEq hev

/-! ### The height -/

/-- The height `cupRise d` of a cup above its lowest point is a smooth function of the time. -/
theorem contDiff_cupRise (d : ℝ) : ContDiff ℝ ∞ (cupRise d) := by
  unfold cupRise
  exact contDiff_id.mul ((contDiff_const.mul (contDiff_smoothStep _ _)).sub contDiff_const)

/-- At the time `0` the cup is at its lowest point: `cupRise d 0 = 0`. -/
@[simp] theorem cupRise_zero (d : ℝ) : cupRise d 0 = 0 := by
  simp [cupRise]

/-- For `0 < d` the height `cupRise d θ` of a cup above its lowest point is nonnegative. -/
theorem cupRise_nonneg (hd : 0 < d) (θ : ℝ) : 0 ≤ cupRise d θ :=
  (turn_drop_mem hd θ).1

/-- For `0 < d` the height `cupRise d θ` of a cup above its lowest point is at most `|θ|`. -/
theorem cupRise_le_abs (hd : 0 < d) (θ : ℝ) : cupRise d θ ≤ |θ| :=
  (turn_drop_mem hd θ).2

/-- After the time `d` the cup rises at unit speed. -/
theorem cupRise_of_ge (hd : 0 < d) (hθ : d ≤ θ) : cupRise d θ = θ := by
  rw [cupRise, smoothStep_of_ge (by linarith) hθ]
  ring

/-- Before the time `-d` the cup falls at unit speed. -/
theorem cupRise_of_le (hd : 0 < d) (hθ : θ ≤ -d) : cupRise d θ = -θ := by
  rw [cupRise, smoothStep_of_le (by linarith) hθ]
  ring

/-- The cup rises after the time `0`. -/
theorem cupRise_lt_of_nonneg (hd : 0 < d) {θ θ' : ℝ} (h0 : 0 ≤ θ) (hlt : θ < θ') :
    cupRise d θ < cupRise d θ' := by
  have h := turnCurve_snd_lt_of_ge (x := 0) (p := 0) (h := 0) hd hlt h0
  simp only [turnCurve, sub_zero, zero_sub, neg_lt_neg_iff] at h
  exact h

/-- The cup falls before the time `0`. -/
theorem cupRise_lt_of_nonpos (hd : 0 < d) {θ θ' : ℝ} (hlt : θ < θ') (h0 : θ' ≤ 0) :
    cupRise d θ' < cupRise d θ := by
  have h := turnCurve_snd_lt_of_le (x := 0) (p := 0) (h := 0) hd hlt h0
  simp only [turnCurve, sub_zero, zero_sub, neg_lt_neg_iff] at h
  exact h

/-- Away from the time `0` the cup is above its lowest point. -/
theorem cupRise_pos (hd : 0 < d) (hθ : θ ≠ 0) : 0 < cupRise d θ := by
  rcases lt_or_gt_of_ne hθ with h | h
  · have := cupRise_lt_of_nonpos hd h le_rfl
    rwa [cupRise_zero] at this
  · have := cupRise_lt_of_nonneg hd le_rfl h
    rwa [cupRise_zero] at this

/-- The vertical speed of the cup. -/
theorem hasDerivAt_cupRise (d θ : ℝ) :
    HasDerivAt (cupRise d)
      (2 * smoothStep (-d) d θ - 1 + θ * (2 * deriv (smoothStep (-d) d) θ)) θ := by
  have hs : HasDerivAt (smoothStep (-d) d) (deriv (smoothStep (-d) d) θ) θ :=
    ((contDiff_smoothStep (-d) d).differentiable (by simp) θ).hasDerivAt
  have h := (hasDerivAt_id θ).mul ((hs.const_mul 2).sub_const 1)
  simp only [id, one_mul] at h
  exact h

/-- A formula for the derivative of the height `cupRise d` of a cup at the time `θ`, in terms of
`smoothStep (-d) d` and its derivative. -/
theorem deriv_cupRise (d θ : ℝ) :
    deriv (cupRise d) θ = 2 * smoothStep (-d) d θ - 1 + θ * (2 * deriv (smoothStep (-d) d) θ) :=
  (hasDerivAt_cupRise d θ).deriv

/-- After the time `0` the vertical speed of the cup is positive. -/
theorem deriv_cupRise_pos (hd : 0 < d) (hθ : 0 < θ) : 0 < deriv (cupRise d) θ := by
  rw [deriv_cupRise]
  have h1 := half_lt_smoothStep_of_pos hd hθ
  have h2 := deriv_smoothStep_nonneg (show -d < d by linarith) θ
  have : 0 ≤ θ * (2 * deriv (smoothStep (-d) d) θ) := mul_nonneg hθ.le (by linarith)
  linarith

/-- Before the time `0` the vertical speed of the cup is negative. -/
theorem deriv_cupRise_neg (hd : 0 < d) (hθ : θ < 0) : deriv (cupRise d) θ < 0 := by
  rw [deriv_cupRise]
  have h1 := smoothStep_lt_half_of_neg hd hθ
  have h2 := deriv_smoothStep_nonneg (show -d < d by linarith) θ
  have : θ * (2 * deriv (smoothStep (-d) d) θ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hθ.le (by linarith)
  linarith

/-- At the time `0` the cup is at its lowest point. -/
theorem deriv_cupRise_zero (hd : 0 < d) : deriv (cupRise d) 0 = 0 := by
  rw [deriv_cupRise]
  have h := smoothStep_midpoint (show -d < d by linarith)
  rw [show (-d + d) / 2 = (0 : ℝ) by ring] at h
  rw [h]
  ring

/-- **The lowest point of the cup is a nondegenerate minimum of the height.** -/
theorem iteratedDeriv_two_cupRise_zero_pos (hd : 0 < d) :
    0 < iteratedDeriv 2 (cupRise d) 0 := by
  have hS : ContDiff ℝ ∞ (smoothStep (-d) d) := contDiff_smoothStep _ _
  have hS' : Differentiable ℝ (deriv (smoothStep (-d) d)) :=
    ((contDiff_infty_iff_deriv.1 hS).2).differentiable (by simp)
  have e : deriv (cupRise d) = fun θ =>
      2 * smoothStep (-d) d θ - 1 + θ * (2 * deriv (smoothStep (-d) d) θ) :=
    funext fun θ => deriv_cupRise d θ
  have h1 : HasDerivAt (smoothStep (-d) d) (deriv (smoothStep (-d) d) 0) 0 :=
    (hS.differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt (deriv (smoothStep (-d) d)) (deriv (deriv (smoothStep (-d) d)) 0) 0 :=
    (hS' 0).hasDerivAt
  have h3 : HasDerivAt (fun θ : ℝ =>
      2 * smoothStep (-d) d θ - 1 + θ * (2 * deriv (smoothStep (-d) d) θ))
      (2 * deriv (smoothStep (-d) d) 0 + (1 * (2 * deriv (smoothStep (-d) d) 0) +
        0 * (2 * deriv (deriv (smoothStep (-d) d)) 0))) 0 :=
    ((h1.const_mul 2).sub_const 1).add ((hasDerivAt_id (0 : ℝ)).mul (h2.const_mul 2))
  have hpos := deriv_smoothStep_midpoint_pos (show -d < d by linarith)
  rw [show (-d + d) / 2 = (0 : ℝ) by ring] at hpos
  rw [iteratedDeriv_succ, iteratedDeriv_one, e, h3.deriv]
  linarith

end RibbonGraphB

end
