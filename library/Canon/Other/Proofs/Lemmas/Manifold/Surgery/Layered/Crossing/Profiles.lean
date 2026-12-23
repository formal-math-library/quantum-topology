import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Profiles of a band slide at a crossing

In turned coordinates round the upper of two crossing curves the slide of the lower one is drawn
by a time, a side and a height as functions of one parameter `u`: the curve keeps to time `0`
below the level for `u ≤ -1/2`, rises to the side `1` of the upper curve while it turns, goes once
backwards along it for `1/2 ≤ u ≤ 61/2`, and returns below.

## Main definitions

* `LayerCrossing.ramp`: zero for `x ≤ 0` and `x` for `1 ≤ x`;
* `LayerCrossing.bandTime`, `bandSide`, `bandHeight`: the three profiles;
* `LayerCrossing.wideTime`: a strictly falling time on a longer interval;
* `LayerCrossing.archHeight`: the height of the arch over the upper curve;
* `LayerCrossing.bandParam`: the parameter as a function of the side far from the crossing;
* `LayerCrossing.phase`: one turn, made away from the crossing.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.LayerCrossing

open Real (smoothTransition)

/-- The step is smooth. -/
private theorem contDiff_S : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff

private theorem deriv_S_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- Zero up to `0` and the identity from `1` on. -/
def ramp (x : ℝ) : ℝ := x * smoothTransition x

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul contDiff_S

theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  simp [ramp, Real.smoothTransition.zero_of_nonpos h]

theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = x := by
  simp [ramp, Real.smoothTransition.one_of_one_le h]

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_or_gt x 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h.le (Real.smoothTransition.nonneg x)

theorem ramp_pos {x : ℝ} (h : 0 < x) : 0 < ramp x :=
  mul_pos h (Real.smoothTransition.pos_of_pos h)

theorem ramp_le_max (x : ℝ) : ramp x ≤ max x 0 := by
  rcases le_or_gt x 0 with h | h
  · rw [ramp_of_nonpos h]; exact le_max_right _ _
  · exact (mul_le_of_le_one_right h.le (Real.smoothTransition.le_one x)).trans (le_max_left _ _)

/-- The slope of the ramp. -/
def rampSlope (x : ℝ) : ℝ := smoothTransition x + x * deriv smoothTransition x

theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (rampSlope x) x := by
  exact ((hasDerivAt_id' x).mul (hasDerivAt_smoothTransition x)).congr_deriv (by simp [rampSlope])

theorem rampSlope_of_one_le {x : ℝ} (h : 1 ≤ x) : rampSlope x = 1 := by
  rw [rampSlope, deriv_smoothTransition_eq_zero (.inr h), Real.smoothTransition.one_of_one_le h]
  simp

theorem rampSlope_of_nonpos {x : ℝ} (h : x ≤ 0) : rampSlope x = 0 := by
  rw [rampSlope, deriv_smoothTransition_eq_zero (.inl h), Real.smoothTransition.zero_of_nonpos h]
  simp

theorem rampSlope_pos {x : ℝ} (h : 0 < x) : 0 < rampSlope x :=
  add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos h)
    (mul_nonneg h.le (deriv_S_nonneg x))

theorem rampSlope_nonneg (x : ℝ) : 0 ≤ rampSlope x := by
  rcases le_or_gt x 0 with h | h
  · rw [rampSlope_of_nonpos h]
  · exact (rampSlope_pos h).le

/-- One for `u ≤ -1/2`, zero for `1/2 ≤ u`: the part of the way still to be climbed. -/
def share (u : ℝ) : ℝ := ramp (1 / 2 - u) / (ramp (1 / 2 - u) + ramp (u + 1 / 2))

theorem share_denom_pos (u : ℝ) : 0 < ramp (1 / 2 - u) + ramp (u + 1 / 2) := by
  rcases lt_or_ge u (1 / 2) with h | h
  · exact add_pos_of_pos_of_nonneg (ramp_pos (by linarith)) (ramp_nonneg _)
  · exact add_pos_of_nonneg_of_pos (ramp_nonneg _) (ramp_pos (by linarith))

theorem contDiff_share : ContDiff ℝ ∞ share :=
  (contDiff_ramp.comp (contDiff_const.sub contDiff_id)).div
    ((contDiff_ramp.comp (contDiff_const.sub contDiff_id)).add
      (contDiff_ramp.comp (contDiff_id.add contDiff_const))) fun u => (share_denom_pos u).ne'

theorem share_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : share u = 1 := by
  rw [share, ramp_of_nonpos (x := u + 1 / 2) (by linarith), add_zero]
  exact div_self (ramp_pos (by linarith)).ne'

theorem share_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : share u = 0 := by
  rw [share, ramp_of_nonpos (x := 1 / 2 - u) (by linarith), zero_div]

theorem share_mem (u : ℝ) : share u ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (ramp_nonneg _) (share_denom_pos u).le,
    (div_le_one (share_denom_pos u)).2 (le_add_of_nonneg_right (ramp_nonneg _))⟩

theorem deriv_share_neg {u : ℝ} (h : u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : deriv share u < 0 := by
  have h₁ := (hasDerivAt_ramp (1 / 2 - u)).comp u ((hasDerivAt_id' u).const_sub (1 / 2))
  have h₂ := (hasDerivAt_ramp (u + 1 / 2)).comp u ((hasDerivAt_id' u).add_const (1 / 2))
  have h₃ := h₁.div (h₁.add h₂) (share_denom_pos u).ne'
  have h₄ : HasDerivAt share _ u := h₃
  rw [h₄.deriv]
  simp only [comp_apply, mul_neg, mul_one, Pi.add_apply]
  refine div_neg_of_neg_of_pos ?_ (pow_pos (share_denom_pos u) 2)
  nlinarith [mul_pos (rampSlope_pos (x := 1 / 2 - u) (by linarith [h.2]))
      (ramp_pos (x := u + 1 / 2) (by linarith [h.1])),
    mul_pos (ramp_pos (x := 1 / 2 - u) (by linarith [h.2]))
      (rampSlope_pos (x := u + 1 / 2) (by linarith [h.1]))]

/-- The time: `0` for `u ≤ -1/2`, falling evenly in the middle, `-1` for `63/2 ≤ u`. -/
def bandTime (u : ℝ) : ℝ := -(ramp (u + 1 / 2) + (63 / 2 - u) - ramp (63 / 2 - u)) / 32

/-- The side: rising evenly outside, `1` in the middle. -/
def bandSide (u : ℝ) : ℝ := 1 + (ramp (u - 61 / 2) - ramp (1 / 2 - u)) / 32

/-- The height: `-1` outside, `0` in the middle. -/
def bandHeight (u : ℝ) : ℝ := -share u - share (31 - u)

theorem contDiff_bandTime : ContDiff ℝ ∞ bandTime :=
  (((contDiff_ramp.comp (contDiff_id.add contDiff_const)).add
    (contDiff_const.sub contDiff_id)).sub
      (contDiff_ramp.comp (contDiff_const.sub contDiff_id))).neg.div_const 32

theorem contDiff_bandSide : ContDiff ℝ ∞ bandSide :=
  contDiff_const.add (((contDiff_ramp.comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_ramp.comp (contDiff_const.sub contDiff_id))).div_const 32)

theorem contDiff_bandHeight : ContDiff ℝ ∞ bandHeight :=
  contDiff_share.neg.sub (contDiff_share.comp (contDiff_const.sub contDiff_id))

theorem bandTime_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : bandTime u = 0 := by
  rw [bandTime, ramp_of_nonpos (x := u + 1 / 2) (by linarith),
    ramp_of_one_le (x := 63 / 2 - u) (by linarith)]
  ring

theorem bandTime_of_ge {u : ℝ} (h : 63 / 2 ≤ u) : bandTime u = -1 := by
  rw [bandTime, ramp_of_one_le (x := u + 1 / 2) (by linarith),
    ramp_of_nonpos (x := 63 / 2 - u) (by linarith)]
  ring

theorem bandTime_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) :
    bandTime u = -(u + 1 / 2) / 32 := by
  rw [bandTime, ramp_of_one_le (x := u + 1 / 2) (by linarith),
    ramp_of_one_le (x := 63 / 2 - u) (by linarith)]
  ring

theorem bandSide_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : bandSide u = 1 + (u - 1 / 2) / 32 := by
  rw [bandSide, ramp_of_nonpos (x := u - 61 / 2) (by linarith),
    ramp_of_one_le (x := 1 / 2 - u) (by linarith)]
  ring

theorem bandSide_of_ge {u : ℝ} (h : 63 / 2 ≤ u) : bandSide u = 1 + (u - 61 / 2) / 32 := by
  rw [bandSide, ramp_of_one_le (x := u - 61 / 2) (by linarith),
    ramp_of_nonpos (x := 1 / 2 - u) (by linarith)]
  ring

theorem bandSide_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) : bandSide u = 1 := by
  rw [bandSide, ramp_of_nonpos (x := u - 61 / 2) (by linarith),
    ramp_of_nonpos (x := 1 / 2 - u) (by linarith)]
  ring

theorem bandHeight_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : bandHeight u = -1 := by
  rw [bandHeight, share_of_le h, share_of_ge (u := 31 - u) (by linarith), sub_zero]

theorem bandHeight_of_ge {u : ℝ} (h : 63 / 2 ≤ u) : bandHeight u = -1 := by
  rw [bandHeight, share_of_ge (u := u) (by linarith), share_of_le (u := 31 - u) (by linarith)]
  norm_num

theorem bandHeight_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) : bandHeight u = 0 := by
  rw [bandHeight, share_of_ge h₁, share_of_ge (u := 31 - u) (by linarith)]
  simp

theorem bandHeight_mem (u : ℝ) : bandHeight u ∈ Icc (-1 : ℝ) 0 := by
  have h₁ := share_mem u
  have h₂ := share_mem (31 - u)
  rcases le_or_gt u (1 / 2) with h | h
  · rw [bandHeight, share_of_ge (u := 31 - u) (by linarith)]
    exact ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  · rw [bandHeight, share_of_ge (u := u) (by linarith)]
    exact ⟨by linarith [h₂.2], by linarith [h₂.1]⟩

/-- The slope of the time. -/
def timeSlope (u : ℝ) : ℝ := -(rampSlope (u + 1 / 2) - 1 + rampSlope (63 / 2 - u)) / 32

/-- The slope of the side. -/
def sideSlope (u : ℝ) : ℝ := (rampSlope (u - 61 / 2) + rampSlope (1 / 2 - u)) / 32

theorem hasDerivAt_bandTime (u : ℝ) : HasDerivAt bandTime (timeSlope u) u := by
  have h₁ := (hasDerivAt_ramp (u + 1 / 2)).comp u ((hasDerivAt_id' u).add_const (1 / 2))
  have h₂ := (hasDerivAt_ramp (63 / 2 - u)).comp u ((hasDerivAt_id' u).const_sub (63 / 2))
  exact (((h₁.add ((hasDerivAt_id' u).const_sub (63 / 2))).sub h₂).neg.div_const 32).congr_deriv
    (by simp only [timeSlope]; ring)

theorem hasDerivAt_bandSide (u : ℝ) : HasDerivAt bandSide (sideSlope u) u := by
  have h₁ := (hasDerivAt_ramp (u - 61 / 2)).comp u ((hasDerivAt_id' u).sub_const (61 / 2))
  have h₂ := (hasDerivAt_ramp (1 / 2 - u)).comp u ((hasDerivAt_id' u).const_sub (1 / 2))
  exact (((h₁.sub h₂).div_const 32).const_add 1).congr_deriv (by simp only [sideSlope]; ring)

theorem timeSlope_nonpos (u : ℝ) : timeSlope u ≤ 0 := by
  rw [timeSlope]
  rcases le_or_gt (1 / 2) u with h | h
  · rw [rampSlope_of_one_le (x := u + 1 / 2) (by linarith)]
    linarith [rampSlope_nonneg (63 / 2 - u)]
  · rw [rampSlope_of_one_le (x := 63 / 2 - u) (by linarith)]
    linarith [rampSlope_nonneg (u + 1 / 2)]

theorem timeSlope_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) :
    timeSlope u = -(1 / 32) := by
  rw [timeSlope, rampSlope_of_one_le (x := u + 1 / 2) (by linarith),
    rampSlope_of_one_le (x := 63 / 2 - u) (by linarith)]
  norm_num

theorem timeSlope_of_out {u : ℝ} (h : u ≤ -(1 / 2) ∨ 63 / 2 ≤ u) : timeSlope u = 0 := by
  rcases h with h | h
  · rw [timeSlope, rampSlope_of_nonpos (x := u + 1 / 2) (by linarith),
      rampSlope_of_one_le (x := 63 / 2 - u) (by linarith)]
    norm_num
  · rw [timeSlope, rampSlope_of_one_le (x := u + 1 / 2) (by linarith),
      rampSlope_of_nonpos (x := 63 / 2 - u) (by linarith)]
    norm_num

theorem sideSlope_nonneg (u : ℝ) : 0 ≤ sideSlope u :=
  div_nonneg (add_nonneg (rampSlope_nonneg _) (rampSlope_nonneg _)) (by norm_num)

theorem sideSlope_of_mid {u : ℝ} (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 61 / 2) : sideSlope u = 0 := by
  rw [sideSlope, rampSlope_of_nonpos (x := u - 61 / 2) (by linarith),
    rampSlope_of_nonpos (x := 1 / 2 - u) (by linarith)]
  norm_num

theorem antitone_bandTime : Antitone bandTime :=
  antitone_of_hasDerivAt_nonpos hasDerivAt_bandTime timeSlope_nonpos

theorem monotone_bandSide : Monotone bandSide :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_bandSide sideSlope_nonneg

theorem bandTime_mem (u : ℝ) : bandTime u ∈ Icc (-1 : ℝ) 0 :=
  ⟨(bandTime_of_ge (le_max_right u (63 / 2))).ge.trans (antitone_bandTime (le_max_left _ _)),
    (antitone_bandTime (min_le_left u (-(1 / 2)))).trans (bandTime_of_le (min_le_right _ _)).le⟩

theorem deriv_bandHeight_pos {u : ℝ} (h : u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    0 < deriv bandHeight u := by
  have he : bandHeight =ᶠ[𝓝 u] fun v => -share v := by
    filter_upwards [Iio_mem_nhds (show u < 61 / 2 by linarith [h.2])] with v hv
    rw [bandHeight, share_of_ge (u := 31 - v) (by linarith [mem_Iio.1 hv]), sub_zero]
  rw [he.deriv_eq, deriv.fun_neg]
  linarith [deriv_share_neg h]

theorem deriv_bandHeight_neg {u : ℝ} (h : u ∈ Ioo (61 / 2 : ℝ) (63 / 2)) :
    deriv bandHeight u < 0 := by
  have he : bandHeight =ᶠ[𝓝 u] fun v => -share (31 - v) := by
    filter_upwards [Ioi_mem_nhds (show 1 / 2 < u by linarith [h.1])] with v hv
    rw [bandHeight, share_of_ge (u := v) (by linarith [mem_Ioi.1 hv])]
    simp
  rw [he.deriv_eq, deriv.fun_neg, deriv_comp_const_sub, neg_neg]
  exact deriv_share_neg ⟨by linarith [h.2], by linarith [h.1]⟩

/-- A time which falls strictly on `(-100, 131)` and keeps within an eighth of its ends outside
`(-50, 81)`. -/
def wideTime (u : ℝ) : ℝ :=
  -(smoothTransition ((u + 100) / 55) / 8 + 3 * smoothTransition
    ((u + 50) / 131) / 4 + smoothTransition ((u - 76) / 55) / 8)

theorem contDiff_wideTime : ContDiff ℝ ∞ wideTime :=
  (((contDiff_S.comp ((contDiff_id.add contDiff_const).div_const 55)).div_const 8).add
    ((contDiff_const.mul (contDiff_S.comp ((contDiff_id.add contDiff_const).div_const 131))).div_const
      4)).add ((contDiff_S.comp ((contDiff_id.sub contDiff_const).div_const 55)).div_const 8) |>.neg

theorem wideTime_mem (u : ℝ) : wideTime u ∈ Icc (-1 : ℝ) 0 := by
  have h := fun x => Real.smoothTransition.nonneg x
  have h' := fun x => Real.smoothTransition.le_one x
  constructor <;> rw [wideTime] <;>
    linarith [h ((u + 100) / 55), h ((u + 50) / 131), h ((u - 76) / 55), h' ((u + 100) / 55),
      h' ((u + 50) / 131), h' ((u - 76) / 55)]

theorem wideTime_of_le {u : ℝ} (h : u ≤ -100) : wideTime u = 0 := by
  simp [wideTime, Real.smoothTransition.zero_of_nonpos (show (u + 100) / 55 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show (u + 50) / 131 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show (u - 76) / 55 ≤ 0 by linarith)]

theorem wideTime_of_ge {u : ℝ} (h : 131 ≤ u) : wideTime u = -1 := by
  simp [wideTime, Real.smoothTransition.one_of_one_le (show 1 ≤ (u + 100) / 55 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ (u + 50) / 131 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ (u - 76) / 55 by linarith)]
  norm_num

theorem wideTime_ge_of_le {u : ℝ} (h : u ≤ -50) : -(1 / 8) ≤ wideTime u := by
  rw [wideTime, Real.smoothTransition.zero_of_nonpos (show (u + 50) / 131 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show (u - 76) / 55 ≤ 0 by linarith)]
  linarith [Real.smoothTransition.le_one ((u + 100) / 55)]

theorem wideTime_le_of_ge {u : ℝ} (h : 81 ≤ u) : wideTime u ≤ -(7 / 8) := by
  rw [wideTime, Real.smoothTransition.one_of_one_le (show 1 ≤ (u + 100) / 55 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ (u + 50) / 131 by linarith)]
  linarith [Real.smoothTransition.nonneg ((u - 76) / 55)]

/-- The slope of the wide time. -/
def wideSlope (u : ℝ) : ℝ :=
  -(deriv smoothTransition
    ((u + 100) / 55) / 55 / 8 + 3 * (deriv smoothTransition ((u + 50) / 131) / 131) / 4 +
    deriv smoothTransition ((u - 76) / 55) / 55 / 8)

theorem hasDerivAt_wideTime (u : ℝ) : HasDerivAt wideTime (wideSlope u) u := by
  have h : ∀ a b : ℝ, HasDerivAt (fun v => smoothTransition ((v + a) / b))
    (deriv smoothTransition ((u + a) / b) / b) u := fun a b => by
    simpa [comp_def, div_eq_mul_inv] using
      (hasDerivAt_smoothTransition ((u + a) / b)).comp u (((hasDerivAt_id' u).add_const a).div_const b)
  exact ((((h 100 55).div_const 8).add (((h 50 131).const_mul 3).div_const 4)).add
    ((show HasDerivAt (fun v => smoothTransition ((v - 76) / 55)) (deriv smoothTransition ((u - 76) / 55) / 55) u by
      simpa [sub_eq_add_neg] using h (-76) 55).div_const 8)).neg

theorem wideSlope_nonpos (u : ℝ) : wideSlope u ≤ 0 := by
  have h := fun x => deriv_S_nonneg x
  rw [wideSlope]
  linarith [h ((u + 100) / 55), h ((u + 50) / 131), h ((u - 76) / 55)]

theorem wideSlope_neg {u : ℝ} (h : u ∈ Ioo (-100 : ℝ) 131) : wideSlope u < 0 := by
  have hn := fun x => deriv_S_nonneg x
  rw [wideSlope]
  rcases lt_or_ge u (-45) with h₁ | h₁
  · linarith [deriv_smoothTransition_pos (x := (u + 100) / 55) (by linarith [h.1]) (by linarith),
      hn ((u + 50) / 131), hn ((u - 76) / 55)]
  · rcases lt_or_ge u 81 with h₂ | h₂
    · linarith [deriv_smoothTransition_pos (x := (u + 50) / 131) (by linarith) (by linarith),
        hn ((u + 100) / 55), hn ((u - 76) / 55)]
    · linarith [deriv_smoothTransition_pos (x := (u - 76) / 55) (by linarith) (by linarith [h.2]),
        hn ((u + 50) / 131), hn ((u + 100) / 55)]

theorem strictAntiOn_wideTime : StrictAntiOn wideTime (Icc (-100) 131) :=
  strictAntiOn_of_deriv_neg
    (convex_Icc _ _) contDiff_wideTime.continuous.continuousOn fun u hu => by
    rw [(hasDerivAt_wideTime u).deriv]
    exact wideSlope_neg (by rwa [interior_Icc] at hu)

/-- The height of the arch: `-1` outside `(-40, 71)`, `1` on `[-34, 65]`. -/
def archHeight (u : ℝ) : ℝ := 2 * (smoothTransition ((u + 40) / 6) * smoothTransition
    ((71 - u) / 6)) - 1

theorem contDiff_archHeight : ContDiff ℝ ∞ archHeight :=
  (contDiff_const.mul ((contDiff_S.comp ((contDiff_id.add contDiff_const).div_const 6)).mul
    (contDiff_S.comp ((contDiff_const.sub contDiff_id).div_const 6)))).sub contDiff_const

theorem archHeight_mem (u : ℝ) : archHeight u ∈ Icc (-1 : ℝ) 1 := by
  have h := mul_nonneg (Real.smoothTransition.nonneg ((u + 40) / 6))
    (Real.smoothTransition.nonneg ((71 - u) / 6))
  have h' := mul_le_one₀ (Real.smoothTransition.le_one ((u + 40) / 6))
    (Real.smoothTransition.nonneg ((71 - u) / 6)) (Real.smoothTransition.le_one ((71 - u) / 6))
  constructor <;> rw [archHeight] <;> linarith

theorem archHeight_of_out {u : ℝ} (h : u ≤ -40 ∨ 71 ≤ u) : archHeight u = -1 := by
  rcases h with h | h
  · simp [archHeight, Real.smoothTransition.zero_of_nonpos (show (u + 40) / 6 ≤ 0 by linarith)]
  · simp [archHeight, Real.smoothTransition.zero_of_nonpos (show (71 - u) / 6 ≤ 0 by linarith)]

theorem archHeight_of_mid {u : ℝ} (h₁ : -34 ≤ u) (h₂ : u ≤ 65) : archHeight u = 1 := by
  rw [archHeight, Real.smoothTransition.one_of_one_le (show 1 ≤ (u + 40) / 6 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ (71 - u) / 6 by linarith)]
  norm_num

theorem bandSide_eq_zero_iff {u : ℝ} : bandSide u = 0 ↔ u = -(63 / 2) := by
  constructor
  · intro h
    have hu : u ≤ -(1 / 2) := by
      by_contra hn
      linarith [monotone_bandSide (not_le.1 hn).le, bandSide_of_le le_rfl]
    rw [bandSide_of_le hu] at h
    linarith
  · rintro rfl
    rw [bandSide_of_le (by norm_num)]
    norm_num

/-- The parameter, from the side of a point outside the crossing. -/
def bandParam (p : ℝ) : ℝ := 32 * (p - 1) + 1 / 2 + 30 * smoothTransition (p - 1 / 2)

theorem contDiff_bandParam : ContDiff ℝ ∞ bandParam :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const).add
    (contDiff_const.mul (contDiff_S.comp (contDiff_id.sub contDiff_const)))

theorem deriv_bandParam_pos (p : ℝ) : 0 < deriv bandParam p := by
  have h := ((((hasDerivAt_id' p).sub_const 1).const_mul 32).add_const (1 / 2)).add
    (((hasDerivAt_smoothTransition (p - 1 / 2)).comp p ((hasDerivAt_id' p).sub_const (1 / 2))).const_mul 30)
  rw [show bandParam = fun v => 32 * (v - 1) + 1 / 2 + 30 * smoothTransition (v - 1 / 2) from rfl]
  rw [show deriv
    (fun v => 32 * (v - 1) + 1 / 2 + 30 * smoothTransition (v - 1 / 2)) p = _ from h.deriv]
  linarith [deriv_S_nonneg (p - 1 / 2)]

theorem strictMono_bandParam : StrictMono bandParam := strictMono_of_deriv_pos deriv_bandParam_pos

theorem bandParam_of_le {p : ℝ} (h : p ≤ 1 / 2) : bandParam p = 32 * (p - 1) + 1 / 2 := by
  rw [bandParam, Real.smoothTransition.zero_of_nonpos (show p - 1 / 2 ≤ 0 by linarith)]
  ring

theorem bandParam_of_ge {p : ℝ} (h : 3 / 2 ≤ p) : bandParam p = 32 * (p - 1) + 61 / 2 := by
  rw [bandParam, Real.smoothTransition.one_of_one_le (show 1 ≤ p - 1 / 2 by linarith)]
  ring

theorem bandSide_bandParam {p : ℝ} (h : p ≤ 1 / 2 ∨ 3 / 2 ≤ p) : bandSide (bandParam p) = p := by
  rcases h with h | h
  · rw [bandParam_of_le h, bandSide_of_le (by linarith)]; ring
  · rw [bandParam_of_ge h, bandSide_of_ge (by linarith)]; ring

/-- One turn in each period, made away from the integers. -/
def phase (x : ℝ) : ℝ := ⌊x⌋ + smoothTransition (2 * (Int.fract x - 1 / 4))

theorem phase_eq {x : ℝ} (n : ℤ) (h : x ∈ Icc ((n : ℝ) - 1 / 4) (n + 5 / 4)) :
    phase x = n + smoothTransition (2 * (x - n - 1 / 4)) := by
  have hf := Int.fract_add_floor x
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hlo : n - 1 ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith [h.1])
  have hhi : ⌊x⌋ < n + 2 := Int.floor_lt.2 (by push_cast; linarith [h.2])
  rcases show ⌊x⌋ = n - 1 ∨ ⌊x⌋ = n ∨ ⌊x⌋ = n + 1 by omega with e | e | e <;>
    rw [phase, e] <;> rw [e] at hf <;> push_cast at hf ⊢
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (Int.fract x - 1 / 4) by linarith [h.1]),
      Real.smoothTransition.zero_of_nonpos (show 2 * (x - n - 1 / 4) ≤ 0 by linarith)]
    ring
  · rw [show Int.fract x = x - n by linarith]
  · rw [Real.smoothTransition.zero_of_nonpos (show 2 * (Int.fract x - 1 / 4) ≤ 0 by linarith [h.2]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (x - n - 1 / 4) by linarith)]
    ring

theorem contDiff_phase : ContDiff ℝ ∞ phase := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hs : ContDiff ℝ ∞ fun y : ℝ => (⌊x⌋ : ℝ) + smoothTransition (2 * (y - ⌊x⌋ - 1 / 4)) :=
    contDiff_const.add (contDiff_S.comp (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).sub contDiff_const)))
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (⌊x⌋ : ℝ) - 1 / 4 < x by linarith [Int.floor_le x])
    (show x < ⌊x⌋ + 5 / 4 by linarith [Int.lt_floor_add_one x])] with y hy
  exact phase_eq _ ⟨hy.1.le, hy.2.le⟩

theorem phase_of_near_zero {x : ℝ} (h₁ : -(1 / 4) ≤ x) (h₂ : x ≤ 1 / 4) : phase x = 0 := by
  rw [phase_eq 0 ⟨by norm_num; linarith, by norm_num; linarith⟩,
    Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)]
  simp

theorem phase_of_near_neg_one {x : ℝ} (h₁ : -(5 / 4) ≤ x) (h₂ : x ≤ -(3 / 4)) :
    phase x = -1 := by
  rw [phase_eq (-1) ⟨by norm_num; linarith, by norm_num; linarith⟩,
    Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)]
  simp

end Canon.LayerCrossing
