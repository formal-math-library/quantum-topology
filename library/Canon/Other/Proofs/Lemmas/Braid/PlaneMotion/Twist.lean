import Canon.Other.Proofs.Lemmas.Analysis.SmoothCutOff
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twists

A twist turns each circle about a centre by a whole number of turns times a profile of the squared
radius that is `0` near the centre and far from it and `1` on a band between. So it takes a point
of the band round the inner disc, which does not move, and at time `1` it brings back every point
at which the profile is `0` or `1`.
-/

noncomputable section

open Set Complex
open scoped ContDiff Real
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {a b b' d x : ℝ}

/-- The rotation about `c` of each circle by the profile times `2πθ`. -/
def turn (c : ℂ) (a b b' d θ : ℝ) (v : ℂ) : ℂ :=
  c + exp (↑(2 * π * θ * smoothCutOff a b b' d (‖v - c‖ ^ 2)) * I) * (v - c)

variable {c : ℂ}

lemma norm_turn_sub (θ : ℝ) (v : ℂ) : ‖turn c a b b' d θ v - c‖ = ‖v - c‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, one_mul]

lemma turn_zero (v : ℂ) : turn c a b b' d 0 v = v := by simp [turn]

lemma turn_turn (θ θ' : ℝ) (v : ℂ) :
    turn c a b b' d θ (turn c a b b' d θ' v) = turn c a b b' d (θ + θ') v := by
  conv_lhs => rw [turn, norm_turn_sub, turn, add_sub_cancel_left, ← mul_assoc, ← exp_add]
  rw [turn]
  congr 3
  push_cast
  ring

lemma turn_of_profile_eq_zero {v : ℂ} (h : smoothCutOff a b b' d (‖v - c‖ ^ 2) = 0) (θ : ℝ) :
    turn c a b b' d θ v = v := by simp [turn, h]

lemma contDiff_turn (c : ℂ) (a b b' d : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => turn c a b b' d p.1 p.2 := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 - c := contDiff_snd.sub contDiff_const
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2 - c‖ ^ 2 := (contDiff_norm_sq ℝ).comp hd
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℂ => smoothCutOff a b b' d (‖p.2 - c‖ ^ 2) :=
    (smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub hn).div_const _))
  exact contDiff_const.add (((ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_fst).mul hp)).mul contDiff_const).cexp.mul hd)

/-- The twist about `c`: the points at squared distance in `[b, b']` go `n` times round, the ones
within `a` or beyond `d` stay. -/
def twist (c : ℂ) (a b b' d : ℝ) (n : ℤ) : PlaneMotion where
  toFun z := turn c a b b' d (n * smoothTransition z)
  invFun z := turn c a b b' d (-(n * smoothTransition z))
  contDiff_toFun := (contDiff_turn c a b b' d).comp (f := fun p : ℝ × ℂ =>
    ((n : ℝ) * smoothTransition p.1, p.2))
    ((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)
  contDiff_invFun := (contDiff_turn c a b b' d).comp (f := fun p : ℝ × ℂ =>
    (-((n : ℝ) * smoothTransition p.1), p.2))
    (((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).neg).prodMk contDiff_snd)
  left_inv z v := by rw [turn_turn, neg_add_cancel, turn_zero]
  right_inv z v := by rw [turn_turn, add_neg_cancel, turn_zero]
  before z hz v := by rw [smoothTransition.zero_of_nonpos hz, mul_zero, turn_zero]
  after z hz v := by rw [smoothTransition.one_of_one_le hz, smoothTransition.one]

lemma twist_toFun (c : ℂ) (a b b' d : ℝ) (n : ℤ) (z : ℝ) (v : ℂ) :
    (twist c a b b' d n).toFun z v = turn c a b b' d (n * smoothTransition z) v := rfl

/-- The points within `a` and beyond `d` never move. -/
lemma twist_toFun_eq_self (hab : a < b) (hbd : b' < d) {v : ℂ}
    (hv : ‖v - c‖ ^ 2 ≤ a ∨ d ≤ ‖v - c‖ ^ 2) (n : ℤ) (z : ℝ) :
    (twist c a b b' d n).toFun z v = v :=
  turn_of_profile_eq_zero
    (hv.elim (smoothCutOff_eq_zero_of_le hab) (smoothCutOff_eq_zero_of_ge hbd)) _

/-- The points of the band go round the centre. -/
lemma twist_toFun_of_mem_band (hab : a < b) (hbd : b' < d) {v : ℂ}
    (hv : ‖v - c‖ ^ 2 ∈ Icc b b') (n : ℤ) (z : ℝ) :
    (twist c a b b' d n).toFun z v =
      c + exp (↑(2 * π * (n * smoothTransition z)) * I) * (v - c) := by
  rw [twist_toFun, turn, smoothCutOff_eq_one hab hbd hv, mul_one]

/-- A point off the two edges of the band is back at time `1`. -/
lemma twist_toFun_one (hab : a < b) (hbd : b' < d) {v : ℂ}
    (hv : ‖v - c‖ ^ 2 ≤ a ∨ d ≤ ‖v - c‖ ^ 2 ∨ ‖v - c‖ ^ 2 ∈ Icc b b') (n : ℤ) :
    (twist c a b b' d n).toFun 1 v = v := by
  rcases hv with h | h | h
  · exact twist_toFun_eq_self hab hbd (Or.inl h) n 1
  · exact twist_toFun_eq_self hab hbd (Or.inr h) n 1
  · rw [twist_toFun_of_mem_band hab hbd h, smoothTransition.one, mul_one,
      show (↑(2 * π * (n : ℝ)) : ℂ) * I = (n : ℂ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, one_mul, add_sub_cancel]

/-- A twist moves nothing outside its disc. -/
lemma supportedIn_twist (hbd : b' < d) (n : ℤ) {C : Set ℂ}
    (hC : ∀ v, ‖v - c‖ ^ 2 < d → v ∈ C) : (twist c a b b' d n).SupportedIn C :=
  fun _ v hv =>
    turn_of_profile_eq_zero (smoothCutOff_eq_zero_of_ge hbd (not_lt.1 fun h => hv (hC v h))) _

end Canon.PlaneMotion
