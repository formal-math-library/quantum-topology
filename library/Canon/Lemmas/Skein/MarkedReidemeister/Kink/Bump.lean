/-
The bump and the plane curve with one loop which are used to turn a framing once.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The kink

The plane curve `t ↦ (t - 2 t β(t), h β(t))`, where `β` is the even bump
`t ↦ exp (-1 / (1 - t²)) / exp (-1)` on `(-1, 1)`, is the first axis with one loop inserted: it
is immersed, it has exactly one double point, at the two parameters `±t₀` with `β(t₀) = 1/2`,
and its tangent makes one full turn.  This file collects the elementary facts about the bump and the
two coordinates of the curve.

## Main definitions and results

* `Skein.FramedKink.bump`: the bump, with its values, its symmetry and the sign of its
  derivative.
* `Skein.FramedKink.kinkX`: the first coordinate `t - 2 t β(t)` of the kink.
* `Skein.FramedKink.eq_or_eq_neg_of_kinkX_eq`: the double points of the kink.
-/

open Set

noncomputable section

namespace Skein.FramedKink

/-- The even bump `t ↦ exp (-1 / (1 - t²)) / exp (-1)` on `(-1, 1)`, zero elsewhere. -/
def bump (t : ℝ) : ℝ :=
  expNegInvGlue (1 - t ^ 2) / expNegInvGlue 1

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ (⊤ : ℕ∞) bump :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _

/-- The bump is differentiable. -/
theorem differentiable_bump : Differentiable ℝ bump :=
  contDiff_bump.differentiable (by simp)

/-- The bump is `1` at the origin. -/
theorem bump_zero : bump 0 = 1 := by
  unfold bump
  have e : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
  rw [e]
  exact div_self (expNegInvGlue.pos_of_pos one_pos).ne'

/-- The bump vanishes outside `(-1, 1)`. -/
theorem bump_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) : bump t = 0 := by
  unfold bump
  rw [expNegInvGlue.zero_of_nonpos, zero_div]
  have := sq_abs t
  nlinarith [abs_nonneg t]

/-- The bump is nonnegative. -/
theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- The bump is positive on `(-1, 1)`. -/
theorem bump_pos {t : ℝ} (h : |t| < 1) : 0 < bump t := by
  refine div_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos one_pos)
  have := sq_abs t
  nlinarith [abs_nonneg t]

/-- The bump is at most `1`. -/
theorem bump_le_one (t : ℝ) : bump t ≤ 1 := by
  unfold bump
  rw [div_le_one (expNegInvGlue.pos_of_pos one_pos)]
  exact expNegInvGlue.monotone (by nlinarith [sq_nonneg t])

/-- The bump is even. -/
theorem bump_neg (t : ℝ) : bump (-t) = bump t := by
  unfold bump
  rw [neg_sq]

/-- On `(-1, 1)` the bump is `exp (-1 / (1 - t²))` divided by its value at the origin. -/
theorem bump_eq_exp {t : ℝ} (h : |t| < 1) :
    bump t = Real.exp (-(1 - t ^ 2)⁻¹) / expNegInvGlue 1 := by
  have h1 : 0 < 1 - t ^ 2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  unfold bump
  rw [expNegInvGlue, if_neg (not_le.2 h1)]

/-- The bump is strictly decreasing on `[0, 1)`, and smaller beyond. -/
theorem bump_lt_bump {t t' : ℝ} (h0 : 0 ≤ t) (h : t < t') (ht : t < 1) : bump t' < bump t := by
  have hc := expNegInvGlue.pos_of_pos one_pos
  rcases lt_or_ge t' 1 with h1 | h1
  · rw [bump_eq_exp (abs_lt.2 ⟨by linarith, ht⟩), bump_eq_exp (abs_lt.2 ⟨by linarith, h1⟩)]
    have hu : 0 < 1 - t ^ 2 := by nlinarith
    have hu' : 0 < 1 - t' ^ 2 := by nlinarith
    have hlt : 1 - t' ^ 2 < 1 - t ^ 2 := by nlinarith
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.2 ?_) hc
    rw [neg_lt_neg_iff]
    exact (inv_lt_inv₀ hu hu').2 hlt
  · rw [bump_of_one_le_abs (le_abs.2 (Or.inl h1))]
    exact bump_pos (abs_lt.2 ⟨by linarith, ht⟩)

/-- Two parameters at which the bump takes the same value are equal up to sign, or both lie
outside `(-1, 1)`. -/
theorem abs_eq_abs_of_bump_eq {t t' : ℝ} (h : bump t = bump t') :
    |t| = |t'| ∨ (1 ≤ |t| ∧ 1 ≤ |t'|) := by
  have key : ∀ a b : ℝ, |a| < |b| → |a| < 1 → bump b < bump a := by
    intro a b hab ha
    have h1 := bump_lt_bump (abs_nonneg a) hab ha
    have e : ∀ x : ℝ, bump |x| = bump x := fun x => by
      rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩
      · rw [hx]
      · rw [hx, bump_neg]
    rwa [e a, e b] at h1
  rcases lt_trichotomy |t| |t'| with hlt | heq | hgt
  · rcases lt_or_ge |t| 1 with h1 | h1
    · exact absurd h (key t t' hlt h1).ne'
    · exact Or.inr ⟨h1, h1.trans hlt.le⟩
  · exact Or.inl heq
  · rcases lt_or_ge |t'| 1 with h1 | h1
    · exact absurd h (key t' t hgt h1).ne
    · exact Or.inr ⟨h1.trans hgt.le, h1⟩

/-- The derivative of the bump on `(-1, 1)`. -/
theorem hasDerivAt_bump {t : ℝ} (h : |t| < 1) :
    HasDerivAt bump
      (Real.exp (-(1 - t ^ 2)⁻¹) * (-(2 * t) / (1 - t ^ 2) ^ 2) / expNegInvGlue 1) t := by
  have h1 : 0 < 1 - t ^ 2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have hu : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    have := ((hasDerivAt_id t).pow 2).const_sub 1
    simpa using this
  have hinv : HasDerivAt (fun t : ℝ => -(1 - t ^ 2)⁻¹) (-(- -(2 * t) / (1 - t ^ 2) ^ 2)) t :=
    (hu.inv h1.ne').neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(1 - t ^ 2)⁻¹) / expNegInvGlue 1)
      (Real.exp (-(1 - t ^ 2)⁻¹) * -(- -(2 * t) / (1 - t ^ 2) ^ 2) / expNegInvGlue 1) t :=
    hinv.exp.div_const (expNegInvGlue 1)
  have heq : bump =ᶠ[nhds t] fun t => Real.exp (-(1 - t ^ 2)⁻¹) / expNegInvGlue 1 := by
    have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds h] with s hs
    exact bump_eq_exp hs
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- The derivative of the bump is positive on `(-1, 0)`. -/
theorem deriv_bump_pos {t : ℝ} (h : -1 < t) (h0 : t < 0) : 0 < deriv bump t := by
  have ht : |t| < 1 := abs_lt.2 ⟨h, by linarith⟩
  rw [(hasDerivAt_bump ht).deriv]
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  have hc := expNegInvGlue.pos_of_pos one_pos
  have h2 : 0 < -(2 * t) / (1 - t ^ 2) ^ 2 := div_pos (by linarith) (by positivity)
  exact div_pos (mul_pos (Real.exp_pos _) h2) hc

/-- The derivative of the bump is negative on `(0, 1)`. -/
theorem deriv_bump_neg {t : ℝ} (h0 : 0 < t) (h : t < 1) : deriv bump t < 0 := by
  have ht : |t| < 1 := abs_lt.2 ⟨by linarith, h⟩
  rw [(hasDerivAt_bump ht).deriv]
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  have hc := expNegInvGlue.pos_of_pos one_pos
  have h2 : -(2 * t) / (1 - t ^ 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) h2) hc

/-- The derivative of the bump vanishes at the origin. -/
theorem deriv_bump_zero : deriv bump 0 = 0 := by
  refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
  rw [bump_zero]
  exact bump_le_one t

/-- The derivative of the bump vanishes outside `(-1, 1)`. -/
theorem deriv_bump_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) : deriv bump t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
  rw [bump_of_one_le_abs h]
  exact bump_nonneg s

/-- The derivative of the bump is odd. -/
theorem deriv_bump_neg_apply (t : ℝ) : deriv bump (-t) = -deriv bump t := by
  have h : HasDerivAt (fun s : ℝ => bump (-s)) (deriv bump (-t) * -1) t :=
    (differentiable_bump (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have e : (fun s : ℝ => bump (-s)) = bump := funext bump_neg
  rw [e] at h
  rw [h.deriv]
  ring

/-- The bump takes the value `1/2` at a point of `(0, 1)`. -/
theorem exists_bump_eq_half : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ bump t₀ = 1 / 2 := by
  have hcont : ContinuousOn bump (Icc (0 : ℝ) 1) := contDiff_bump.continuous.continuousOn
  have hmem : (1 / 2 : ℝ) ∈ Icc (bump 1) (bump 0) := by
    rw [bump_zero, bump_of_one_le_abs (by simp)]
    constructor <;> norm_num
  obtain ⟨t₀, ht₀, h⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  refine ⟨t₀, lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_, h⟩
  · rintro rfl
    rw [bump_zero] at h
    norm_num at h
  · rintro rfl
    rw [bump_of_one_le_abs (by simp)] at h
    norm_num at h

/-! ### The first coordinate of the kink -/

/-- The first coordinate `t - 2 t β(t)` of the kink. -/
def kinkX (t : ℝ) : ℝ :=
  t - 2 * t * bump t

/-- The first coordinate of the kink is smooth. -/
theorem contDiff_kinkX : ContDiff ℝ (⊤ : ℕ∞) kinkX :=
  contDiff_id.sub ((contDiff_const.mul contDiff_id).mul contDiff_bump)

/-- Outside `(-1, 1)` the first coordinate of the kink is the parameter. -/
theorem kinkX_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) : kinkX t = t := by
  unfold kinkX
  rw [bump_of_one_le_abs h]
  ring

/-- The first coordinate of the kink is odd. -/
theorem kinkX_neg (t : ℝ) : kinkX (-t) = -kinkX t := by
  unfold kinkX
  rw [bump_neg]
  ring

/-- The derivative of the first coordinate of the kink. -/
theorem deriv_kinkX (t : ℝ) : deriv kinkX t = 1 - 2 * bump t - 2 * t * deriv bump t := by
  have h : HasDerivAt kinkX (1 - (2 * 1 * bump t + 2 * t * deriv bump t)) t :=
    (hasDerivAt_id t).sub ((((hasDerivAt_id t).const_mul 2)).mul
      (differentiable_bump t).hasDerivAt)
  rw [h.deriv]
  ring

/-- **The double points of the kink.**  Two different parameters at which the kink passes
through the same point are opposite, and the bump is `1/2` there. -/
theorem eq_or_eq_neg_of_kinkX_eq {t t' : ℝ} (hx : kinkX t = kinkX t') (hb : bump t = bump t') :
    t = t' ∨ (t' = -t ∧ bump t = 1 / 2) := by
  rcases abs_eq_abs_of_bump_eq hb with h | ⟨h1, h2⟩
  · rcases abs_eq_abs.1 h with h | h
    · exact Or.inl h
    · by_cases h0 : t = t'
      · exact Or.inl h0
      · refine Or.inr ⟨by rw [h, neg_neg], ?_⟩
        rw [h, kinkX_neg] at hx
        have hx0 : kinkX t' = 0 := by linarith
        have ht' : t' ≠ 0 := by
          rintro rfl
          exact h0 (by rw [h, neg_zero])
        unfold kinkX at hx0
        have h3 : t' * (1 - 2 * bump t') = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 ht'
        · rw [hb]
          linarith
  · rw [kinkX_of_one_le_abs h1, kinkX_of_one_le_abs h2] at hx
    exact Or.inl hx

/-- For `|t| ≤ 1` the first coordinate of the kink, with the loop scaled by `u ∈ [0, 1]`, stays
in `[-1, 1]`. -/
theorem abs_sub_mul_bump_le {t u : ℝ} (ht : |t| ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |t - u * (2 * t * bump t)| ≤ 1 := by
  have h1 : t - u * (2 * t * bump t) = t * (1 - 2 * u * bump t) := by ring
  rw [h1, abs_mul]
  have h2 : |1 - 2 * u * bump t| ≤ 1 := by
    have hb0 := bump_nonneg t
    have hb1 := bump_le_one t
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hu0 hb0, mul_le_one₀ hu1 hb0 hb1]
  calc |t| * |1 - 2 * u * bump t| ≤ 1 * 1 :=
        mul_le_mul ht h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end Skein.FramedKink
