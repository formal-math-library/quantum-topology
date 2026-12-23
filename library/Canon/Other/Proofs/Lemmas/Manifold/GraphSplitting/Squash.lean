import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp

/-!
# Squashing the line into an interval

For `0 ≤ a` and `0 < δ` the function `squashTo a δ` is smooth, has positive derivative, is the
identity on `[-a, a]` and takes its values in `(-(a + 3 δ), a + 3 δ)`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.GraphSplitting

/-- The denominator of `flatCap`. -/
def capDenom (x : ℝ) : ℝ := 1 + x * expNegInvGlue x

/-- A smooth increasing function below `3`, equal to `x` for `x ≤ 0`. -/
def flatCap (x : ℝ) : ℝ := x / capDenom x

/-- The denominator is at least one. -/
theorem one_le_capDenom (x : ℝ) : 1 ≤ capDenom x := by
  rcases le_or_gt x 0 with h | h
  · simp [capDenom, expNegInvGlue.zero_of_nonpos h]
  · simp [capDenom, mul_nonneg h.le (expNegInvGlue.nonneg x)]

/-- The denominator is positive. -/
theorem capDenom_pos (x : ℝ) : 0 < capDenom x := one_pos.trans_le (one_le_capDenom x)

/-- `flatCap` is smooth. -/
theorem contDiff_flatCap : ContDiff ℝ ∞ flatCap :=
  contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff)) fun x =>
    (capDenom_pos x).ne'

/-- `flatCap` is the identity on the left of zero. -/
theorem flatCap_of_nonpos {x : ℝ} (h : x ≤ 0) : flatCap x = x := by
  simp [flatCap, capDenom, expNegInvGlue.zero_of_nonpos h]

/-- `flatCap` stays below `3`. -/
theorem flatCap_lt (x : ℝ) : flatCap x < 3 := by
  rw [flatCap, div_lt_iff₀ (capDenom_pos x)]
  rcases le_or_gt x 1 with h | h
  · linarith [one_le_capDenom x]
  · have he : Real.exp (-1) ≤ expNegInvGlue x := by
      rw [expNegInvGlue, if_neg (by linarith), Real.exp_le_exp, neg_le_neg_iff]
      exact inv_le_one_of_one_le₀ h.le
    have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    have := mul_le_mul_of_nonneg_left (h3.trans he) (by linarith : 0 ≤ x)
    rw [capDenom]
    linarith

/-- `flatCap` has positive derivative. -/
theorem deriv_flatCap_pos (x : ℝ) : 0 < deriv flatCap x := by
  rcases le_or_gt x 0 with h | h
  · have hd : HasDerivWithinAt flatCap 1 (Iic x) x :=
      (hasDerivWithinAt_id x (Iic x)).congr_of_mem
        (fun y (hy : y ≤ x) => flatCap_of_nonpos (hy.trans h)) (mem_Iic.2 le_rfl)
    have := (uniqueDiffWithinAt_Iic x).eq_deriv _ hd
      (contDiff_flatCap.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
    rw [← this]
    exact one_pos
  · set g := expNegInvGlue x with hg
    have hgx : HasDerivAt expNegInvGlue (g * (x ^ 2)⁻¹) x := by
      have he : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
        filter_upwards [Ioi_mem_nhds h] with y (hy : 0 < y)
        simp [expNegInvGlue, not_le.2 hy]
      refine (((hasDerivAt_inv h.ne').neg.exp).congr_deriv ?_).congr_of_eventuallyEq he
      simp [hg, expNegInvGlue, not_le.2 h]
    have hD : HasDerivAt capDenom (g + x * (g * (x ^ 2)⁻¹)) x :=
      (((hasDerivAt_id x).mul hgx).const_add 1).congr_deriv (by simp [hg])
    have hf := (hasDerivAt_id x).div hD (capDenom_pos x).ne'
    rw [show deriv flatCap x = _ from hf.deriv]
    refine div_pos ?_ (pow_pos (capDenom_pos x) 2)
    have hlt : g < 1 := by
      rw [hg, expNegInvGlue, if_neg (not_le.2 h), Real.exp_lt_one_iff]
      simpa using h
    rw [capDenom, ← hg, id]
    field_simp
    nlinarith

/-- The line squashed from above into the half line below `a + 3 δ`. -/
def capAbove (a δ x : ℝ) : ℝ := a + δ * flatCap ((x - a) / δ)

/-- A smooth increasing function, the identity on `[-a, a]`, with values of absolute value
below `a + 3 δ`. -/
def squashTo (a δ x : ℝ) : ℝ := capAbove a δ (-capAbove a δ (-x))

variable {a δ : ℝ}

/-- The upper squash is smooth. -/
theorem contDiff_capAbove : ContDiff ℝ ∞ (capAbove a δ) :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_flatCap.comp ((contDiff_id.sub contDiff_const).div_const δ)))

/-- The upper squash is the identity below `a`. -/
theorem capAbove_of_le (hδ : 0 < δ) {x : ℝ} (h : x ≤ a) : capAbove a δ x = x := by
  rw [capAbove, flatCap_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  field_simp
  ring

/-- The upper squash stays below `a + 3 δ`. -/
theorem capAbove_lt (hδ : 0 < δ) (x : ℝ) : capAbove a δ x < a + 3 * δ := by
  rw [capAbove]
  nlinarith [flatCap_lt ((x - a) / δ)]

/-- The upper squash has positive derivative. -/
theorem hasDerivAt_capAbove (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (capAbove a δ) (deriv flatCap ((x - a) / δ)) x :=
  ((((contDiff_flatCap.differentiable (by simp) _).hasDerivAt.comp x
    (((hasDerivAt_id x).sub_const a).div_const δ)).const_mul δ).const_add a).congr_deriv
    (by simp only [id]; field_simp)

/-- `squashTo` is smooth. -/
theorem contDiff_squashTo : ContDiff ℝ ∞ (squashTo a δ) :=
  contDiff_capAbove.comp (contDiff_capAbove.comp contDiff_neg).neg

/-- `squashTo` is the identity on `[-a, a]`. -/
theorem squashTo_eq_self (hδ : 0 < δ) {x : ℝ} (hx : |x| ≤ a) : squashTo a δ x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [squashTo, capAbove_of_le hδ (by linarith : -x ≤ a), neg_neg, capAbove_of_le hδ h2]

/-- `squashTo` fixes zero. -/
theorem squashTo_zero (ha : 0 ≤ a) (hδ : 0 < δ) : squashTo a δ 0 = 0 :=
  squashTo_eq_self hδ (by simpa using ha)

/-- The values of `squashTo` are below `a + 3 δ` in absolute value. -/
theorem abs_squashTo_lt (ha : 0 ≤ a) (hδ : 0 < δ) (x : ℝ) : |squashTo a δ x| < a + 3 * δ := by
  rw [abs_lt]
  refine ⟨?_, capAbove_lt hδ _⟩
  rw [squashTo]
  rcases le_or_gt (-capAbove a δ (-x)) a with h | h
  · rw [capAbove_of_le hδ h]
    linarith [capAbove_lt (a := a) hδ (-x)]
  · have hmono : StrictMono (capAbove a δ) := strictMono_of_deriv_pos fun y => by
      rw [(hasDerivAt_capAbove hδ y).deriv]; exact deriv_flatCap_pos _
    linarith [hmono h, capAbove_of_le hδ (le_refl a)]

/-- `squashTo` has positive derivative. -/
theorem deriv_squashTo_pos (hδ : 0 < δ) (x : ℝ) : 0 < deriv (squashTo a δ) x := by
  have h1 : HasDerivAt (fun y => -capAbove a δ (-y)) (deriv flatCap ((-x - a) / δ)) x :=
    (((hasDerivAt_capAbove hδ (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv (by simp)
  rw [show deriv (squashTo a δ) x = _ from ((hasDerivAt_capAbove hδ _).comp x h1).deriv]
  exact mul_pos (deriv_flatCap_pos _) (deriv_flatCap_pos _)

/-- `squashTo` is injective. -/
theorem squashTo_injective (hδ : 0 < δ) : Function.Injective (squashTo a δ) :=
  (strictMono_of_deriv_pos (deriv_squashTo_pos hδ)).injective

end Canon.GraphSplitting

end
