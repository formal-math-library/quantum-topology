/-
The curve of a born annulus, continued straight beyond its ends.
-/
import Canon.Lemmas.Lasagna.PairStrands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Born curves

The radius `bornRadius` of a born annulus is continued beyond the unit interval to a function on
the line that falls up to `1/2`, rises after it and is unbounded; the parameter of the arc is
replaced by one that stands still near the ends.  The resulting curve of pairs leaves its birth
straight, so it can be continued through further shells.

## Main definitions

* `Lasagna.bornHeight`: the continued radius.
* `Lasagna.bornTime ε`: the parameter that stands still on the `ε`-ends.
* `Lasagna.bornCurve k i ε c`: the curve scaled by `c`, run from the negative to the positive end.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna

/-- A smooth function that vanishes up to `0` and increases without bound after it. -/
private def ramp (x : ℝ) : ℝ := x * expNegInvGlue x

private theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul expNegInvGlue.contDiff

private theorem ramp_of_nonpos {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  simp [ramp, expNegInvGlue.zero_of_nonpos hx]

private theorem deriv_ramp_ge (x : ℝ) : expNegInvGlue x ≤ deriv ramp x := by
  have hd := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h : HasDerivAt ramp (1 * expNegInvGlue x + x * deriv expNegInvGlue x) x :=
    (hasDerivAt_id x).mul hd
  rw [h.deriv, one_mul]
  rcases le_or_gt x 0 with hx | hx
  · have h0 : deriv expNegInvGlue x = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
        rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.nonneg y)
    simp [h0]
  · linarith [mul_nonneg hx.le (expNegInvGlue.monotone.deriv_nonneg (x := x))]

/-- The radius of a born annulus continued to the line. -/
def bornHeight (s : ℝ) : ℝ := bornRadius s + 10 * (ramp (s - 1) + ramp (-s))

/-- The continued radius is smooth. -/
theorem contDiff_bornHeight : ContDiff ℝ ∞ bornHeight := by
  unfold bornHeight bornRadius
  exact (contDiff_const.sub ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const
    _)).add (contDiff_const.mul ((contDiff_ramp.comp (contDiff_id.sub contDiff_const)).add
      (contDiff_ramp.comp contDiff_neg)))

/-- On the unit interval it is the radius. -/
theorem bornHeight_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : bornHeight s = bornRadius s := by
  rw [bornHeight, ramp_of_nonpos (by linarith [hs.2]), ramp_of_nonpos (by linarith [hs.1])]
  ring

/-- It is symmetric about `1/2`. -/
theorem bornHeight_one_sub (s : ℝ) : bornHeight (1 - s) = bornHeight s := by
  rw [bornHeight, bornHeight, bornRadius, bornRadius,
    show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub,
    show (1 : ℝ) - s - 1 = -s by ring, show -(1 - s) = s - 1 by ring]
  ring

/-- After `1/2` it rises. -/
theorem deriv_bornHeight_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < deriv bornHeight s := by
  have hR : HasDerivAt bornRadius (-(Real.cos (Real.pi * s) * Real.pi / 4)) s := by
    have h := (((hasDerivAt_id s).const_mul Real.pi).sin.div_const 4).const_sub (1 : ℝ)
    simp only [id, mul_one] at h
    exact h
  have h1 : HasDerivAt (fun u => ramp (u - 1)) (deriv ramp (s - 1)) s := by
    simpa [Function.comp_def] using
      ((contDiff_ramp.differentiable (by simp)) _).hasDerivAt.comp s ((hasDerivAt_id s).sub_const 1)
  have h2 : HasDerivAt (fun u => ramp (-u)) 0 s := by
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < s by linarith)] with u hu
    exact ramp_of_nonpos (by linarith [show (0 : ℝ) < u from hu])
  have h : HasDerivAt bornHeight
      (-(Real.cos (Real.pi * s) * Real.pi / 4) + 10 * (deriv ramp (s - 1) + 0)) s :=
    hR.add ((h1.add h2).const_mul 10)
  rw [h.deriv]
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hg := deriv_ramp_ge (s - 1)
  have hn := expNegInvGlue.nonneg (s - 1)
  rcases lt_or_ge s (3 / 2) with h3 | h3
  · have hc : Real.cos (Real.pi * s) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    nlinarith
  · have he : (1 / 8 : ℝ) ≤ expNegInvGlue (s - 1) := by
      refine le_trans ?_ (expNegInvGlue.monotone (show (1 / 2 : ℝ) ≤ s - 1 by linarith))
      have h2 : (2 : ℝ) ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have := Real.exp_le_exp.2 (neg_le_neg h2)
      rw [show -(3 * Real.log 2) = Real.log (1 / 8) by
        rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring,
        Real.exp_log (by norm_num)] at this
      norm_num [expNegInvGlue] at this ⊢
      exact this
    nlinarith [Real.cos_le_one (Real.pi * s)]

/-- Before `1/2` it falls. -/
theorem deriv_bornHeight_neg {s : ℝ} (hs : s < 1 / 2) : deriv bornHeight s < 0 := by
  have h := deriv_bornHeight_pos (show 1 / 2 < 1 - s by linarith)
  have e : bornHeight = fun u => bornHeight (1 - u) := funext fun u => (bornHeight_one_sub u).symm
  rw [e, deriv_comp_const_sub]
  linarith

/-- It is strictly increasing after `1/2`. -/
theorem strictMonoOn_bornHeight : StrictMonoOn bornHeight (Ici (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_bornHeight.continuous.continuousOn
    fun x hx => deriv_bornHeight_pos (by simpa using hx)

/-- Equal values come from symmetric points. -/
theorem eq_or_eq_one_sub_of_bornHeight_eq {s t : ℝ} (h : bornHeight s = bornHeight t) :
    s = t ∨ s = 1 - t := by
  have key : ∀ {a b : ℝ}, 1 / 2 ≤ a → 1 / 2 ≤ b → bornHeight a = bornHeight b → a = b :=
    fun ha hb e => strictMonoOn_bornHeight.injOn ha hb e
  rcases le_total (1 / 2) s with hs | hs <;> rcases le_total (1 / 2) t with ht | ht
  · exact .inl (key hs ht h)
  · exact .inr (key hs (show 1 / 2 ≤ 1 - t by linarith) (by rw [bornHeight_one_sub]; exact h))
  · right
    linarith [key (show 1 / 2 ≤ 1 - s by linarith) ht (by rw [bornHeight_one_sub]; exact h)]
  · left
    linarith [key (show 1 / 2 ≤ 1 - s by linarith) (show 1 / 2 ≤ 1 - t by linarith)
      (by rw [bornHeight_one_sub, bornHeight_one_sub]; exact h)]

/-- Its least value is `3/4`. -/
theorem le_bornHeight (s : ℝ) : 3 / 4 ≤ bornHeight s := by
  have h : bornHeight (1 / 2) = 3 / 4 := by
    rw [bornHeight_eq ⟨by norm_num, by norm_num⟩, bornRadius,
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  rcases le_total (1 / 2) s with hs | hs
  · exact h ▸ strictMonoOn_bornHeight.monotoneOn self_mem_Ici hs hs
  · rw [← bornHeight_one_sub]
    exact h ▸ strictMonoOn_bornHeight.monotoneOn self_mem_Ici (show 1 / 2 ≤ 1 - s by linarith)
      (show 1 / 2 ≤ 1 - s by linarith)

/-- Every value from `1` on is taken after the unit interval. -/
theorem exists_bornHeight_eq {y : ℝ} (hy : 1 ≤ y) : ∃ s, 1 ≤ s ∧ bornHeight s = y := by
  set b : ℝ := y + 4
  have hb : 2 ≤ b - 1 := by simp only [b]; linarith
  have h1 : bornHeight 1 = 1 := by
    rw [bornHeight_eq ⟨by norm_num, le_rfl⟩, bornRadius, mul_one, Real.sin_pi]
    norm_num
  have he : (1 / 4 : ℝ) ≤ expNegInvGlue (b - 1) := by
    refine le_trans ?_ (expNegInvGlue.monotone hb)
    have h4 : (1 / 2 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := Real.exp_le_exp.2 (neg_le_neg h4)
    rw [show -(2 * Real.log 2) = Real.log (1 / 4) by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
      Real.exp_log (by norm_num)] at this
    norm_num [expNegInvGlue] at this ⊢
    exact this
  have hr : 2 * (b - 1) ≤ 10 * ramp (b - 1) := by
    unfold ramp
    nlinarith
  have hn : 0 ≤ ramp (-b) := by rw [ramp_of_nonpos (by linarith)]
  have hyb : y ≤ bornHeight b := by
    simp only [bornHeight, bornRadius]
    have := Real.sin_le_one (Real.pi * b)
    linarith
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ b by linarith)
    contDiff_bornHeight.continuous.continuousOn ⟨by rw [h1]; exact hy, hyb⟩
  exact ⟨s, hs.1, e⟩

/-- The parameter of the arc that stands still on the `ε`-ends and is the identity in between. -/
def bornTime (ε s : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((s - (1 - 2 * ε)) / ε)) *
      (Real.smoothTransition ((s - ε) / ε) * s) +
    Real.smoothTransition ((s - (1 - 2 * ε)) / ε)

/-- It is smooth. -/
theorem contDiff_bornTime (ε : ℝ) : ContDiff ℝ ∞ (bornTime ε) := by
  have h : ∀ a : ℝ, ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((s - a) / ε) := fun a =>
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
  exact ((contDiff_const.sub (h _)).mul ((h ε).mul contDiff_id)).add (h _)

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)

include hε hε' in
/-- It is `0` at the first end. -/
theorem bornTime_of_le {s : ℝ} (hs : s ≤ ε) : bornTime ε s = 0 := by
  rw [bornTime, Real.smoothTransition.zero_of_nonpos (x := (s - (1 - 2 * ε)) / ε)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
    Real.smoothTransition.zero_of_nonpos (x := (s - ε) / ε)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
  ring

include hε in
/-- It is `1` at the other end. -/
theorem bornTime_of_ge {s : ℝ} (hs : 1 - ε ≤ s) : bornTime ε s = 1 := by
  rw [bornTime, Real.smoothTransition.one_of_one_le (x := (s - (1 - 2 * ε)) / ε)
    ((one_le_div hε).2 (by linarith))]
  ring

include hε in
/-- It is the identity between the ends. -/
theorem bornTime_of_mem {s : ℝ} (hs : s ∈ Icc (2 * ε) (1 - 2 * ε)) : bornTime ε s = s := by
  rw [bornTime, Real.smoothTransition.zero_of_nonpos (x := (s - (1 - 2 * ε)) / ε)
    (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hε.le),
    Real.smoothTransition.one_of_one_le (x := (s - ε) / ε)
    ((one_le_div hε).2 (by linarith [hs.1]))]
  ring

include hε hε' in
/-- Before `1/2` it stays between `0` and the point, after `1/2` between the point and `1`. -/
theorem bornTime_bounds {s : ℝ} :
    (s ≤ 1 / 2 → bornTime ε s ∈ Icc 0 (max s 0)) ∧
      (1 / 2 ≤ s → bornTime ε s ∈ Icc (min s 1) 1) := by
  constructor <;> intro h
  · rw [bornTime, Real.smoothTransition.zero_of_nonpos (x := (s - (1 - 2 * ε)) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    simp only [sub_zero, one_mul, add_zero]
    rcases le_total s 0 with h0 | h0
    · rw [Real.smoothTransition.zero_of_nonpos (x := (s - ε) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
      simp
    · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) h0,
        (mul_le_of_le_one_left h0 (Real.smoothTransition.le_one _)).trans (le_max_left _ _)⟩
  · rw [bornTime, Real.smoothTransition.one_of_one_le (x := (s - ε) / ε)
      ((one_le_div hε).2 (by linarith)), one_mul]
    set u := Real.smoothTransition ((s - (1 - 2 * ε)) / ε) with hu
    have hu0 : 0 ≤ u := Real.smoothTransition.nonneg _
    have hu1 : u ≤ 1 := Real.smoothTransition.le_one _
    rcases le_total s 1 with h1 | h1
    · rw [min_eq_left h1]
      constructor <;> nlinarith
    · rw [min_eq_right h1, show u = 1 from Real.smoothTransition.one_of_one_le
        ((one_le_div hε).2 (by linarith))]
      simp

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The curve of a born annulus with straight ends, scaled by `c`, from the negative end to the
positive one. -/
def bornCurve (ε c : ℝ) (u : ℝ) : ℝ × ℂ :=
  (c * bornHeight (1 - u), bornArc k i (bornTime ε (1 - u)))

/-- The curve is smooth. -/
theorem contDiff_bornCurve (ε c : ℝ) : ContDiff ℝ ∞ (bornCurve k i ε c) :=
  (contDiff_const.mul (contDiff_bornHeight.comp (contDiff_const.sub contDiff_id))).prodMk
    (((contDiff_bornArc k i).comp (contDiff_bornTime ε)).comp (contDiff_const.sub contDiff_id))

end Lasagna

end
