/-
The profile functions of the plumbing immersion of the punctured torus in the twice-punctured
disc: a height profile, a shear, a turn and a lift.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Profile functions of the plumbing immersion

The plumbing immersion of the once-punctured torus in the twice-punctured disc is written with
four smooth functions of one real variable, all built from `Real.smoothTransition`.

* `Skein.TwicePuncturedDisc.Plumbing.level t = t / (2 √(1 + t²))`: a smooth increasing function
  with positive derivative and values in `(-1/2, 1/2)`, the height profile.
* `Skein.TwicePuncturedDisc.Plumbing.shear`: a smooth antitone step, equal to `1` on
  `x ≤ -1/100` and to `0` on `x ≥ 1/100`, with `shear 0 = 1 - (2/5)/π`.
* `Skein.TwicePuncturedDisc.Plumbing.turn`: a smooth odd monotone function, equal to `2 x` on
  `|x| ≤ 1/4`, to `1` on `x ≥ 1/2` and to `-1` on `x ≤ -1/2`, strictly increasing with positive
  derivative on `|x| < 1/2`.
* `Skein.TwicePuncturedDisc.Plumbing.lift`: a smooth even `2π`-periodic function of an angle
  `θ` with values in `[0, 1]`, equal to `1` where `cos θ ≥ 199/200` and to `0` where
  `cos θ ≤ 197/200`.
-/

open scoped ContDiff
open Real

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The height profile -/

/-- The height profile `t ↦ t / (2 √(1 + t²))`, a smooth increasing bijection of the real line
onto the interval `(-1/2, 1/2)`. -/
def level (t : ℝ) : ℝ :=
  t / (2 * √(1 + t ^ 2))

/-- The height profile vanishes at `0`. -/
theorem level_zero : level 0 = 0 := by simp [level]

/-- The height profile is odd. -/
theorem level_neg (t : ℝ) : level (-t) = -level t := by
  simp [level, neg_div]

/-- The height profile is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => 1 + t ^ 2 := contDiff_const.add (contDiff_id.pow 2)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    h1.sqrt fun t => by positivity
  exact contDiff_id.div (contDiff_const.mul h2) fun t => by positivity

/-- The derivative of the height profile at `t` is `1 / (2 (1 + t²) √(1 + t²))`. -/
theorem hasDerivAt_level (t : ℝ) :
    HasDerivAt level (1 / (2 * (1 + t ^ 2) * √(1 + t ^ 2))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt hpos.le
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (2 * t / (2 * √(1 + t ^ 2))) t :=
    h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun t : ℝ => 2 * √(1 + t ^ 2)) (2 * (2 * t / (2 * √(1 + t ^ 2)))) t :=
    h2.const_mul 2
  have h4 : HasDerivAt level
      ((1 * (2 * √(1 + t ^ 2)) - t * (2 * (2 * t / (2 * √(1 + t ^ 2))))) /
        (2 * √(1 + t ^ 2)) ^ 2) t :=
    (hasDerivAt_id t).div h3 (by positivity)
  have e : 1 / (2 * (1 + t ^ 2) * √(1 + t ^ 2)) =
      (1 * (2 * √(1 + t ^ 2)) - t * (2 * (2 * t / (2 * √(1 + t ^ 2))))) /
        (2 * √(1 + t ^ 2)) ^ 2 := by
    field_simp
    nlinarith [hsq]
  rw [e]
  exact h4

/-- The derivative of the height profile is positive. -/
theorem deriv_level_pos (t : ℝ) : 0 < deriv level t := by
  rw [(hasDerivAt_level t).deriv]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 hpos
  positivity

/-- The height profile is strictly increasing. -/
theorem strictMono_level : StrictMono level :=
  strictMono_of_deriv_pos deriv_level_pos

/-- The height profile takes its values in the interval `(-1/2, 1/2)`. -/
theorem abs_level_lt (t : ℝ) : |level t| < 1 / 2 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 hpos
  have hlt : |t| < √(1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  rw [level, abs_div, abs_of_pos (by positivity : 0 < 2 * √(1 + t ^ 2)),
    div_lt_iff₀ (by positivity)]
  linarith

/-! ### The shear -/

/-- The shear profile: a smooth antitone step, equal to `1` on `x ≤ -1/100` and to `0` on
`x ≥ 1/100`, with the value `1 - (2/5)/π` at `0`. -/
def shear (x : ℝ) : ℝ :=
  1 - 2 / 5 / π * smoothTransition (100 * x + 1) -
    (1 - 2 / 5 / π) * smoothTransition (100 * x)

/-- The number `(2/5)/π` is positive. -/
theorem two_fifths_div_pi_pos : 0 < 2 / 5 / π := by positivity

/-- The number `(2/5)/π` is less than `1`. -/
theorem two_fifths_div_pi_lt_one : 2 / 5 / π < 1 := by
  rw [div_lt_one pi_pos]
  linarith [pi_gt_three]

/-- The shear is `1` to the left of `-1/100`. -/
theorem shear_of_le {x : ℝ} (h : x ≤ -1 / 100) : shear x = 1 := by
  rw [shear, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The shear is `0` to the right of `1/100`. -/
theorem shear_of_ge {x : ℝ} (h : 1 / 100 ≤ x) : shear x = 0 := by
  rw [shear, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The value of the shear at `0` is `1 - (2/5)/π`. -/
theorem shear_zero : shear 0 = 1 - 2 / 5 / π := by
  rw [shear, mul_zero, zero_add, smoothTransition.one, smoothTransition.zero]
  ring

/-- `π` times the value of the shear at `0` is `π - 2/5`. -/
theorem pi_mul_shear_zero : π * shear 0 = π - 2 / 5 := by
  rw [shear_zero]
  field_simp

/-- The shear is smooth. -/
theorem contDiff_shear : ContDiff ℝ ∞ shear := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (100 * x + 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (100 * x) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_const.sub (contDiff_const.mul h1)).sub (contDiff_const.mul h2)

/-- The shear is antitone. -/
theorem antitone_shear : Antitone shear := by
  intro x y hxy
  have h1 : smoothTransition (100 * x + 1) ≤ smoothTransition (100 * y + 1) :=
    smoothTransition.monotone (by linarith)
  have h2 : smoothTransition (100 * x) ≤ smoothTransition (100 * y) :=
    smoothTransition.monotone (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 two_fifths_div_pi_pos.le
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 two_fifths_div_pi_lt_one.le)
  rw [shear, shear]
  linarith

/-- The shear is nonnegative. -/
theorem shear_nonneg (x : ℝ) : 0 ≤ shear x := by
  rw [← shear_of_ge (le_max_left (1 / 100) x)]
  exact antitone_shear (le_max_right _ _)

/-- The shear is at most `1`. -/
theorem shear_le_one (x : ℝ) : shear x ≤ 1 := by
  rw [← shear_of_le (min_le_left (-1 / 100) x)]
  exact antitone_shear (min_le_right _ _)

/-- The derivative of the shear is nonpositive. -/
theorem deriv_shear_nonpos (x : ℝ) : deriv shear x ≤ 0 := by
  have h : Monotone fun x => -shear x := fun x y hxy => neg_le_neg (antitone_shear hxy)
  have h' := h.deriv_nonneg (x := x)
  rw [deriv.fun_neg] at h'
  linarith

/-! ### The turn -/

/-- The turn profile: a smooth odd monotone function, equal to `2 x` on `|x| ≤ 1/4`, to `1` on
`x ≥ 1/2` and to `-1` on `x ≤ -1/2`. -/
def turn (x : ℝ) : ℝ :=
  2 * x * (1 - smoothTransition (4 * x - 1) - smoothTransition (-(4 * x) - 1)) +
    (smoothTransition (4 * x - 1) - smoothTransition (-(4 * x) - 1))

/-- The turn is odd. -/
theorem turn_neg (x : ℝ) : turn (-x) = -turn x := by
  rw [turn, turn, show 4 * -x - 1 = -(4 * x) - 1 by ring, show -(4 * -x) - 1 = 4 * x - 1 by ring]
  ring

/-- The turn vanishes at `0`. -/
theorem turn_zero : turn 0 = 0 := by
  have h := turn_neg 0
  rw [neg_zero] at h
  linarith

/-- For `x ≥ 0` the turn is `1 - (1 - S (4 x - 1)) (1 - 2 x)`, with `S` the smooth
transition. -/
theorem turn_of_nonneg {x : ℝ} (h : 0 ≤ x) :
    turn x = 1 - (1 - smoothTransition (4 * x - 1)) * (1 - 2 * x) := by
  rw [turn, smoothTransition.zero_of_nonpos (by linarith : -(4 * x) - 1 ≤ 0)]
  ring

/-- The turn is `2 x` on `|x| ≤ 1/4`. -/
theorem turn_of_abs_le {x : ℝ} (h : |x| ≤ 1 / 4) : turn x = 2 * x := by
  have h' := abs_le.1 h
  rw [turn, smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos
    (by linarith)]
  ring

/-- The turn is `1` on `x ≥ 1/2`. -/
theorem turn_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : turn x = 1 := by
  rw [turn_of_nonneg (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The turn is `-1` on `x ≤ -1/2`. -/
theorem turn_of_le {x : ℝ} (h : x ≤ -1 / 2) : turn x = -1 := by
  have h1 := turn_neg (-x)
  rw [neg_neg, turn_of_ge (x := -x) (by linarith)] at h1
  exact h1

/-- The turn is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  have h0 : ContDiff ℝ ∞ fun x : ℝ => 4 * x := contDiff_const.mul contDiff_id
  have h1 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (4 * x - 1) :=
    smoothTransition.contDiff.comp (h0.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (-(4 * x) - 1) :=
    smoothTransition.contDiff.comp (h0.neg.sub contDiff_const)
  exact ((contDiff_const.mul contDiff_id).mul ((contDiff_const.sub h1).sub h2)).add (h1.sub h2)

/-- The turn is strictly increasing on `[0, 1/2]`. -/
theorem turn_lt_turn_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 2) :
    turn x < turn y := by
  rw [turn_of_nonneg hx, turn_of_nonneg (hx.trans hxy.le)]
  have h1 : smoothTransition (4 * x - 1) ≤ smoothTransition (4 * y - 1) :=
    smoothTransition.monotone (by linarith)
  have h2 : smoothTransition (4 * x - 1) < 1 := smoothTransition.lt_one_of_lt_one (by linarith)
  have h3 : smoothTransition (4 * y - 1) ≤ 1 := smoothTransition.le_one _
  nlinarith

/-- The turn is nonnegative on `x ≥ 0`. -/
theorem turn_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ turn x := by
  rcases le_or_gt x (1 / 2) with h' | h'
  · rcases h.eq_or_lt with rfl | hpos
    · rw [turn_zero]
    · rw [← turn_zero]
      exact (turn_lt_turn_of_nonneg le_rfl hpos h').le
  · rw [turn_of_ge h'.le]
    exact zero_le_one

/-- The turn is at most `1`. -/
theorem turn_le_one (x : ℝ) : turn x ≤ 1 := by
  rcases le_or_gt 0 x with h | h
  · rcases lt_or_ge x (1 / 2) with h' | h'
    · rw [← turn_of_ge (le_refl (1 / 2))]
      exact (turn_lt_turn_of_nonneg h h' le_rfl).le
    · rw [turn_of_ge h']
  · have h1 := turn_nonneg (neg_nonneg.2 h.le)
    rw [turn_neg] at h1
    linarith

/-- The turn is at least `-1`. -/
theorem neg_one_le_turn (x : ℝ) : -1 ≤ turn x := by
  have h := turn_le_one (-x)
  rw [turn_neg] at h
  linarith

/-- The turn takes its values in `[-1, 1]`. -/
theorem abs_turn_le_one (x : ℝ) : |turn x| ≤ 1 :=
  abs_le.2 ⟨neg_one_le_turn x, turn_le_one x⟩

/-- The turn is monotone. -/
theorem monotone_turn : Monotone turn := by
  have key : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → turn x ≤ turn y := by
    intro x y hx hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rcases le_or_gt y (1 / 2) with hy | hy
      · exact (turn_lt_turn_of_nonneg hx hlt hy).le
      · rw [turn_of_ge hy.le]
        exact turn_le_one x
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact key hx hxy
  · rcases le_or_gt 0 y with hy | hy
    · have h1 := turn_nonneg (neg_nonneg.2 hx.le)
      rw [turn_neg] at h1
      linarith [turn_nonneg hy]
    · have h1 := key (neg_nonneg.2 hy.le) (neg_le_neg hxy)
      rw [turn_neg, turn_neg] at h1
      linarith

/-- The turn is strictly increasing on `[-1/2, 1/2]`. -/
theorem strictMonoOn_turn : StrictMonoOn turn (Set.Icc (-1 / 2) (1 / 2)) := by
  intro x hx y hy hxy
  rcases le_or_gt 0 x with h | h
  · exact turn_lt_turn_of_nonneg h hxy hy.2
  · rcases lt_or_ge 0 y with h' | h'
    · have h1 := turn_lt_turn_of_nonneg le_rfl (neg_pos.2 h) (by linarith [hx.1])
      have h2 := turn_lt_turn_of_nonneg le_rfl h' hy.2
      rw [turn_neg, turn_zero] at h1
      rw [turn_zero] at h2
      linarith
    · have h1 := turn_lt_turn_of_nonneg (neg_nonneg.2 h') (neg_lt_neg hxy) (by linarith [hx.1])
      rw [turn_neg, turn_neg] at h1
      linarith

/-- The turn is positive exactly on `x > 0`. -/
theorem turn_pos_iff {x : ℝ} : 0 < turn x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    have h1 := monotone_turn (not_lt.1 hx)
    rw [turn_zero] at h1
    linarith
  · intro h
    rcases le_or_gt x (1 / 2) with h' | h'
    · rw [← turn_zero]
      exact turn_lt_turn_of_nonneg le_rfl h h'
    · rw [turn_of_ge h'.le]
      exact one_pos

/-- The turn vanishes only at `0`. -/
theorem turn_eq_zero_iff {x : ℝ} : turn x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 := turn_pos_iff.2 (neg_pos.2 hx)
      rw [turn_neg, h] at h1
      simp at h1
    · exact hx
    · have h1 := turn_pos_iff.2 hx
      rw [h] at h1
      exact absurd h1 (lt_irrefl _)
  · rintro rfl
    exact turn_zero

/-- The turn is `1` exactly on `x ≥ 1/2`. -/
theorem turn_eq_one_iff {x : ℝ} : turn x = 1 ↔ 1 / 2 ≤ x := by
  refine ⟨fun h => ?_, turn_of_ge⟩
  by_contra hx
  rw [not_le] at hx
  rcases le_or_gt 0 x with h0 | h0
  · have h1 := turn_lt_turn_of_nonneg h0 hx le_rfl
    rw [h, turn_of_ge le_rfl] at h1
    exact lt_irrefl _ h1
  · have h1 := monotone_turn h0.le
    rw [h, turn_zero] at h1
    linarith

/-- The turn is `-1` exactly on `x ≤ -1/2`. -/
theorem turn_eq_neg_one_iff {x : ℝ} : turn x = -1 ↔ x ≤ -1 / 2 := by
  have h := turn_eq_one_iff (x := -x)
  rw [turn_neg] at h
  constructor
  · intro h1
    have h2 := h.1 (by rw [h1, neg_neg])
    linarith
  · exact turn_of_le

/-- The turn has the sign of its argument. -/
theorem turn_mul_self_nonneg (x : ℝ) : 0 ≤ turn x * x := by
  rcases le_or_gt 0 x with h | h
  · exact mul_nonneg (turn_nonneg h) h
  · have h1 := turn_nonneg (neg_nonneg.2 h.le)
    rw [turn_neg] at h1
    nlinarith

/-- The derivative of the turn is nonnegative. -/
theorem deriv_turn_nonneg (x : ℝ) : 0 ≤ deriv turn x :=
  monotone_turn.deriv_nonneg

/-- Inside `|x| < 1/4` the derivative of the turn is `2`. -/
theorem hasDerivAt_turn_of_abs_lt {x : ℝ} (h : |x| < 1 / 4) : HasDerivAt turn 2 x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  refine h1.congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : ℝ | |y| < 1 / 4} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds h] with y hy
  exact turn_of_abs_le (le_of_lt hy)

/-- The derivative of the turn is positive on `|x| < 1/2`. -/
theorem deriv_turn_pos {x : ℝ} (h : |x| < 1 / 2) : 0 < deriv turn x := by
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  have hS : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have d1 : HasDerivAt (fun y : ℝ => 4 * y - 1) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul 4).sub_const 1
  have d2 : HasDerivAt (fun y : ℝ => -(4 * y) - 1) (-4) x := by
    simpa using ((hasDerivAt_id x).const_mul 4).neg.sub_const 1
  have e1 := (hS (4 * x - 1)).hasDerivAt.comp x d1
  have e2 := (hS (-(4 * x) - 1)).hasDerivAt.comp x d2
  have hx2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have key := (hx2.mul (((hasDerivAt_const x (1 : ℝ)).sub e1).sub e2)).add (e1.sub e2)
  have hk : HasDerivAt turn
      (2 * (1 - smoothTransition (4 * x - 1) - smoothTransition (-(4 * x) - 1)) +
        2 * x * (0 - deriv smoothTransition (4 * x - 1) * 4 -
          deriv smoothTransition (-(4 * x) - 1) * -4) +
        (deriv smoothTransition (4 * x - 1) * 4 -
          deriv smoothTransition (-(4 * x) - 1) * -4)) x := key
  have hd : deriv turn x = 2 * (1 - smoothTransition (4 * x - 1) -
      smoothTransition (-(4 * x) - 1)) +
      4 * deriv smoothTransition (4 * x - 1) * (1 - 2 * x) +
      4 * deriv smoothTransition (-(4 * x) - 1) * (1 + 2 * x) := by
    rw [hk.deriv]
    ring
  rw [hd]
  have n1 : 0 ≤ deriv smoothTransition (4 * x - 1) := smoothTransition.monotone.deriv_nonneg
  have n2 : 0 ≤ deriv smoothTransition (-(4 * x) - 1) := smoothTransition.monotone.deriv_nonneg
  have hpos : 0 < 1 - smoothTransition (4 * x - 1) - smoothTransition (-(4 * x) - 1) := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [smoothTransition.zero_of_nonpos (by linarith : -(4 * x) - 1 ≤ 0)]
      linarith [smoothTransition.lt_one_of_lt_one (by linarith : 4 * x - 1 < 1)]
    · rw [smoothTransition.zero_of_nonpos (by linarith : 4 * x - 1 ≤ 0)]
      linarith [smoothTransition.lt_one_of_lt_one (by linarith : -(4 * x) - 1 < 1)]
  have m1 : 0 ≤ 4 * deriv smoothTransition (4 * x - 1) * (1 - 2 * x) :=
    mul_nonneg (mul_nonneg (by norm_num) n1) (by linarith)
  have m2 : 0 ≤ 4 * deriv smoothTransition (-(4 * x) - 1) * (1 + 2 * x) :=
    mul_nonneg (mul_nonneg (by norm_num) n2) (by linarith)
  linarith

/-! ### The lift -/

/-- The lift profile, a function of an angle `θ`: a smooth step of `cos θ`, equal to `1` where
`cos θ ≥ 199/200` and to `0` where `cos θ ≤ 197/200`. -/
def lift (θ : ℝ) : ℝ :=
  smoothTransition (100 * cos θ - 197 / 2)

/-- The lift is `1` where `cos θ ≥ 199/200`. -/
theorem lift_of_le_cos {θ : ℝ} (h : 199 / 200 ≤ cos θ) : lift θ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The lift is `0` where `cos θ ≤ 197/200`. -/
theorem lift_of_cos_le {θ : ℝ} (h : cos θ ≤ 197 / 200) : lift θ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The lift is `1` at the angle `0`. -/
theorem lift_zero : lift 0 = 1 :=
  lift_of_le_cos (by rw [cos_zero]; norm_num)

/-- The lift is `0` at the angle `π`. -/
theorem lift_pi : lift π = 0 :=
  lift_of_cos_le (by rw [cos_pi]; norm_num)

/-- The lift is nonnegative. -/
theorem lift_nonneg (θ : ℝ) : 0 ≤ lift θ :=
  smoothTransition.nonneg _

/-- The lift is at most `1`. -/
theorem lift_le_one (θ : ℝ) : lift θ ≤ 1 :=
  smoothTransition.le_one _

/-- The lift is even. -/
theorem lift_neg (θ : ℝ) : lift (-θ) = lift θ := by
  rw [lift, lift, cos_neg]

/-- The lift has period `2π`. -/
theorem lift_add_two_pi (θ : ℝ) : lift (θ + 2 * π) = lift θ := by
  rw [lift, lift, cos_add_two_pi]

/-- The lift is invariant under adding an integer multiple of `2π`. -/
theorem lift_add_int_mul_two_pi (θ : ℝ) (n : ℤ) : lift (θ + n * (2 * π)) = lift θ := by
  rw [lift, lift, cos_add_int_mul_two_pi]

/-- The lift is invariant under subtracting `2π`. -/
theorem lift_sub_two_pi (θ : ℝ) : lift (θ - 2 * π) = lift θ := by
  rw [lift, lift, cos_sub_two_pi]

/-- The lift is smooth. -/
theorem contDiff_lift : ContDiff ℝ ∞ lift :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_cos).sub contDiff_const)

/-- The lift is `0` where `cos θ ≤ 0`. -/
theorem lift_of_cos_nonpos {θ : ℝ} (h : cos θ ≤ 0) : lift θ = 0 :=
  lift_of_cos_le (by linarith)

/-- The lift is `1` where `cos θ ≥ 0` and `|sin θ| ≤ 1/50`. -/
theorem lift_of_abs_sin_le {θ : ℝ} (h : |sin θ| ≤ 1 / 50) (hc : 0 ≤ cos θ) : lift θ = 1 := by
  refine lift_of_le_cos ?_
  have h1 : sin θ ^ 2 ≤ (1 / 50) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sin_sq_add_cos_sq θ]

/-- The lift is `1` exactly where `cos θ ≥ 199/200`. -/
theorem lift_eq_one_iff {θ : ℝ} : lift θ = 1 ↔ 199 / 200 ≤ cos θ := by
  rw [lift, smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- The lift is `0` exactly where `cos θ ≤ 197/200`. -/
theorem lift_eq_zero_iff {θ : ℝ} : lift θ = 0 ↔ cos θ ≤ 197 / 200 := by
  rw [lift, smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

end Skein.TwicePuncturedDisc.Plumbing
