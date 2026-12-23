import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The profile of a smoothed corner

The flat function `t ↦ 8 exp (-1 / (1 - t / c))` below `c`, zero from `c` on, takes each value in
`(0, 2]` once, at a positive height that tends to `c` with the value to zero; and the shift that
carries that height to zero, linear on both sides up to `±ρ`.

## Main definitions

* `Canon.CornerSmoothing.cornerProfile`, `Canon.CornerSmoothing.cornerHeight`
* `Canon.CornerSmoothing.shiftUp`, `Canon.CornerSmoothing.shiftDown`

## Main results

* `Canon.CornerSmoothing.le_cornerProfile_iff`, `Canon.CornerSmoothing.continuousOn_cornerHeight`
* `Canon.CornerSmoothing.shiftDown_shiftUp`, `Canon.CornerSmoothing.shiftUp_shiftDown`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.CornerSmoothing

/-- A smooth function that falls to zero at `c` and is zero from there on. -/
def cornerProfile (c t : ℝ) : ℝ := 8 * expNegInvGlue (1 - t / c)

/-- The height below `c` at which the profile takes a positive value; `c` for the others. -/
def cornerHeight (c q : ℝ) : ℝ := if q ≤ 0 then c else c * (1 - (Real.log (8 / q))⁻¹)

variable {c : ℝ}

/-- The profile is smooth. -/
theorem contDiff_cornerProfile : ContDiff ℝ ∞ (cornerProfile c) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.div_const c)))

/-- The profile is not negative. -/
theorem cornerProfile_nonneg (c t : ℝ) : 0 ≤ cornerProfile c t :=
  mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)

/-- The profile vanishes from `c` on. -/
theorem cornerProfile_of_le (hc : 0 < c) {t : ℝ} (ht : c ≤ t) : cornerProfile c t = 0 := by
  rw [cornerProfile, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ((one_le_div hc).2 ht)), mul_zero]

/-- The profile is positive below `c`. -/
theorem cornerProfile_pos (hc : 0 < c) {t : ℝ} (ht : t < c) : 0 < cornerProfile c t :=
  mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (sub_pos.2 ((div_lt_one hc).2 ht)))

/-- The profile vanishes from `c` on only. -/
theorem cornerProfile_eq_zero_iff (hc : 0 < c) {t : ℝ} : cornerProfile c t = 0 ↔ c ≤ t :=
  ⟨fun h => not_lt.1 fun hlt => (cornerProfile_pos hc hlt).ne' h, cornerProfile_of_le hc⟩

/-- Above an eighth of `c` the profile is below three. -/
theorem cornerProfile_lt_three (hc : 0 < c) {t : ℝ} (ht : c / 8 ≤ t) : cornerProfile c t < 3 := by
  rcases le_or_gt c t with h | h
  · rw [cornerProfile_of_le hc h]; norm_num
  set x := 1 - t / c
  have hx : 0 < x := sub_pos.2 ((div_lt_one hc).2 h)
  have hx' : x ≤ 7 / 8 := by
    have : 1 / 8 ≤ t / c := by rw [le_div_iff₀ hc]; linarith
    linarith
  have hinv : 8 / 7 ≤ x⁻¹ := by
    rw [show (8 : ℝ) / 7 = (7 / 8)⁻¹ by norm_num]
    exact inv_anti₀ hx hx'
  rw [cornerProfile, expNegInvGlue, if_neg (not_le.2 hx)]
  have h1 : Real.exp (-x⁻¹) ≤ (Real.exp (8 / 7))⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : (8 : ℝ) / 3 < Real.exp (8 / 7) := by
    have e : Real.exp (8 / 7) = Real.exp 1 * Real.exp (1 / 7) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith [Real.exp_one_gt_d9, Real.add_one_le_exp (1 / 7 : ℝ), Real.exp_pos (1 / 7 : ℝ)]
  have h3 : (Real.exp (8 / 7))⁻¹ < 3 / 8 := by
    rw [show (3 : ℝ) / 8 = (8 / 3)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) h2
  linarith

/-- The height of a value up to two is positive and at most `c`. -/
theorem cornerHeight_mem (hc : 0 < c) {q : ℝ} (hq : q ≤ 2) :
    cornerHeight c q ∈ Ioc (c / 5) c := by
  rw [cornerHeight]
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  have hlog : 5 / 4 < Real.log (8 / q) := by
    have h4 : 2 * Real.log 2 ≤ Real.log (8 / q) := by
      rw [show 2 * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (not_le.1 h)]
      linarith
    linarith [Real.log_two_gt_d9]
  have hi : (Real.log (8 / q))⁻¹ < 4 / 5 := by
    rw [show (4 : ℝ) / 5 = (5 / 4)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hlog
  have hi0 : 0 < (Real.log (8 / q))⁻¹ := inv_pos.2 (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

/-- The height of zero. -/
theorem cornerHeight_of_nonpos {q : ℝ} (hq : q ≤ 0) : cornerHeight c q = c := if_pos hq

/-- For a value in `(0, 2]` the profile is at least it up to its height. -/
theorem le_cornerProfile_iff (hc : 0 < c) {q t : ℝ} (hq0 : 0 < q) (hq : q ≤ 2) :
    q ≤ cornerProfile c t ↔ t ≤ cornerHeight c q := by
  have hL : 0 < Real.log (8 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  rw [cornerHeight, if_neg (not_le.2 hq0)]
  rcases le_or_gt c t with h | h
  · rw [cornerProfile_of_le hc h]
    refine iff_of_false (not_le.2 hq0) (not_le.2 ?_)
    have : 0 < c * (Real.log (8 / q))⁻¹ := mul_pos hc (inv_pos.2 hL)
    linarith
  set x := 1 - t / c
  have hx : 0 < x := sub_pos.2 ((div_lt_one hc).2 h)
  rw [cornerProfile, expNegInvGlue, if_neg (not_le.2 hx), ← div_le_iff₀' (by norm_num),
    ← Real.log_le_iff_le_exp (by positivity), show Real.log (q / 8) = -Real.log (8 / q) by
      rw [← Real.log_inv, inv_div], neg_le_neg_iff, inv_le_comm₀ hx hL,
    show t ≤ c * (1 - (Real.log (8 / q))⁻¹) ↔ t / c ≤ 1 - (Real.log (8 / q))⁻¹ from
      (div_le_iff₀' hc).symm]
  constructor <;> intro <;> linarith

/-- A value in `[0, 2]` is the profile only at its height, or from `c` on for zero. -/
theorem eq_cornerProfile_iff (hc : 0 < c) {q t : ℝ} (hq0 : 0 < q) (hq : q ≤ 2) :
    cornerProfile c t = q ↔ t = cornerHeight c q := by
  have hmono : ∀ {a a' : ℝ}, a < a' → a < c → cornerProfile c a' < cornerProfile c a := by
    intro a a' haa ha
    rcases le_or_gt c a' with h | h
    · rw [cornerProfile_of_le hc h]; exact cornerProfile_pos hc ha
    have hxa : 0 < 1 - a' / c := sub_pos.2 ((div_lt_one hc).2 h)
    have hlt : 1 - a' / c < 1 - a / c := by
      have := div_lt_div_of_pos_right haa hc
      linarith
    rw [cornerProfile, cornerProfile, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 hxa),
      if_neg (not_le.2 (hxa.trans hlt))]
    have := Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hxa hlt))
    linarith
  have hlt : cornerHeight c q < c := by
    rw [cornerHeight, if_neg (not_le.2 hq0)]
    have hL : 0 < Real.log (8 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
    have : 0 < c * (Real.log (8 / q))⁻¹ := mul_pos hc (inv_pos.2 hL)
    linarith
  have hval : cornerProfile c (cornerHeight c q) = q := by
    refine le_antisymm (not_lt.1 fun h => ?_) ((le_cornerProfile_iff hc hq0 hq).2 le_rfl)
    -- a little above the height the profile is still above the value
    have hev : ∀ᶠ a in 𝓝 (cornerHeight c q), q < cornerProfile c a :=
      (contDiff_cornerProfile.continuous.tendsto _).eventually_const_lt h
    obtain ⟨a, ha, ha'⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (cornerHeight c q)))).exists
    exact (mem_Ioi.1 ha').not_ge ((le_cornerProfile_iff hc hq0 hq).1 ha.le)
  refine ⟨fun h => ?_, fun h => h ▸ hval⟩
  rcases lt_trichotomy t (cornerHeight c q) with hcase | hcase | hcase
  · exact absurd (h.trans hval.symm) (hmono hcase (hcase.trans hlt)).ne'
  · exact hcase
  · exact absurd (h.trans hval.symm) (hmono hcase hlt).ne

/-- The height depends continuously on the value. -/
theorem continuousOn_cornerHeight : ContinuousOn (cornerHeight c) (Iic 2) := by
  intro q hq
  rcases lt_trichotomy q 0 with h | h | h
  · exact (continuousWithinAt_const (b := c)).congr_of_eventuallyEq
      (mem_nhdsWithin_of_mem_nhds (mem_of_superset (Iio_mem_nhds h) fun y (hy : y < 0) =>
        cornerHeight_of_nonpos hy.le)) (cornerHeight_of_nonpos h.le)
  · subst h
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, cornerHeight_of_nonpos le_rfl, ← nhdsLE_sup_nhdsGT, tendsto_sup]
    constructor
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy =>
        (cornerHeight_of_nonpos hy).symm)
    · have hlim : Tendsto (fun y : ℝ => c * (1 - (Real.log (8 / y))⁻¹)) (𝓝[>] 0) (𝓝 c) := by
        have h1 : Tendsto (fun y : ℝ => 8 / y) (𝓝[>] 0) atTop :=
          tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
        simpa using ((Real.tendsto_log_atTop.comp h1).inv_tendsto_atTop.const_sub 1).const_mul c
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) =>
        (if_neg (not_le.2 hy)).symm)
  · have hne : Real.log (8 / q) ≠ 0 :=
      (Real.log_pos (by rw [lt_div_iff₀ h]; linarith [show q ≤ 2 from hq])).ne'
    have hcont : ContinuousAt (fun y : ℝ => c * (1 - (Real.log (8 / y))⁻¹)) q :=
      continuousAt_const.mul (continuousAt_const.sub (((continuousAt_const.div continuousAt_id
        h.ne').log (div_ne_zero (by norm_num) h.ne')).inv₀ hne))
    exact hcont.continuousWithinAt.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (Ioi_mem_nhds h) fun y (hy : 0 < y) => if_neg (not_le.2 hy)))
        (if_neg (not_le.2 h))

/-- The derivative of the profile below `c` is negative. -/
theorem deriv_cornerProfile_neg (hc : 0 < c) {t : ℝ} (ht : t < c) :
    ∃ d < 0, HasDerivAt (cornerProfile c) d t := by
  set x := 1 - t / c
  have hx : 0 < x := sub_pos.2 ((div_lt_one hc).2 ht)
  have hin : HasDerivAt (fun a => 1 - a / c) (-(1 / c)) t :=
    ((hasDerivAt_id t).div_const c).const_sub 1
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx.ne').neg.exp
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [expNegInvGlue, if_neg (not_le.2 (mem_Ioi.1 hy))]
  refine ⟨8 * (Real.exp (-x⁻¹) * (x ^ 2)⁻¹ * -(1 / c)), ?_,
    (HasDerivAt.comp (h₂ := expNegInvGlue) (h := fun a => 1 - a / c) t hg hin).const_mul 8⟩
  have : 0 < Real.exp (-x⁻¹) * (x ^ 2)⁻¹ := by positivity
  nlinarith [one_div_pos.2 hc]

/-- From `c` on the derivative of the profile is zero. -/
theorem hasDerivAt_cornerProfile_zero (hc : 0 < c) {t : ℝ} (ht : c ≤ t) :
    HasDerivAt (cornerProfile c) 0 t := by
  have hmin : IsLocalMin (cornerProfile c) t := Eventually.of_forall fun a => by
    rw [cornerProfile_of_le hc ht]; exact cornerProfile_nonneg c a
  exact hmin.deriv_eq_zero ▸
    (contDiff_cornerProfile.differentiable (by simp)).differentiableAt.hasDerivAt

/-- The shift that lifts zero to `τ` and fades out at `±ρ`. -/
def shiftUp (ρ τ t : ℝ) : ℝ := τ * max 0 (1 - |t| / ρ)

/-- The shift that undoes it. -/
def shiftDown (ρ τ t : ℝ) : ℝ :=
  min 0 (max (-τ * (ρ - t) / (ρ - τ)) (-τ * (ρ + t) / (ρ + τ)))

variable {ρ τ t : ℝ}

/-- The shift up moves only between `-ρ` and `ρ`. -/
theorem shiftUp_of_le (hρ : 0 < ρ) (ht : ρ ≤ |t|) : shiftUp ρ τ t = 0 := by
  rw [shiftUp, max_eq_left (sub_nonpos.2 ((one_le_div hρ).2 ht)), mul_zero]

/-- The shift down moves only between `-ρ` and `ρ`. -/
theorem shiftDown_of_le (hτ : 0 ≤ τ) (hτρ : τ < ρ) (ht : ρ ≤ |t|) : shiftDown ρ τ t = 0 := by
  refine min_eq_left ?_
  rcases le_abs'.1 ht with h | h
  · exact le_max_of_le_right (div_nonneg (by nlinarith) (by linarith))
  · exact le_max_of_le_left (div_nonneg (by nlinarith) (by linarith))

/-- Between `-ρ` and `ρ` the shift down is linear on each side of `τ`. -/
theorem shiftDown_eq (hτ : 0 ≤ τ) (hτρ : τ < ρ) (ht : |t| < ρ) :
    t + shiftDown ρ τ t =
      if τ ≤ t then (t - τ) * ρ / (ρ - τ) else (t - τ) * ρ / (ρ + τ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have ha : -τ * (ρ - t) / (ρ - τ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  have hb : -τ * (ρ + t) / (ρ + τ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  have hd : (0 : ℝ) < ρ - τ := by linarith
  have hs : (0 : ℝ) < ρ + τ := by linarith
  rw [shiftDown, min_eq_right (max_le ha hb)]
  split_ifs with h
  · rw [max_eq_left]
    · field_simp; ring
    · rw [div_le_div_iff₀ hs hd]; nlinarith [mul_nonneg hτ (sub_nonneg.2 h)]
  · rw [max_eq_right]
    · field_simp; ring
    · rw [div_le_div_iff₀ hd hs]; nlinarith [mul_nonneg hτ (sub_nonneg.2 (not_le.1 h).le)]

/-- Down after up. -/
theorem shiftDown_shiftUp (hτ : 0 ≤ τ) (hτρ : τ < ρ) (ht : |t| < ρ) :
    |t + shiftUp ρ τ t| < ρ ∧ shiftDown ρ τ (t + shiftUp ρ τ t) = -shiftUp ρ τ t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hρ : 0 < ρ := hτ.trans_lt hτρ
  have hd : (0 : ℝ) < ρ - τ := by linarith
  have hs : (0 : ℝ) < ρ + τ := by linarith
  have hu : shiftUp ρ τ t = τ * (1 - |t| / ρ) := by
    rw [shiftUp, max_eq_right (sub_nonneg.2 ((div_le_one hρ).2 ht.le))]
  rcases le_or_gt 0 t with h | h
  · have he : t + shiftUp ρ τ t = τ + t * (ρ - τ) / ρ := by
      rw [hu, abs_of_nonneg h]; field_simp; ring
    have hle : τ ≤ t + shiftUp ρ τ t := by
      rw [he]; exact le_add_of_nonneg_right (by positivity)
    have hin : |t + shiftUp ρ τ t| < ρ := by
      rw [abs_of_nonneg (hτ.trans hle), he, ← lt_sub_iff_add_lt', div_lt_iff₀ hρ]
      nlinarith
    refine ⟨hin, ?_⟩
    have := shiftDown_eq hτ hτρ hin
    rw [if_pos hle, he] at this
    have e : (τ + t * (ρ - τ) / ρ - τ) * ρ / (ρ - τ) = t := by field_simp; ring
    have h' := this.trans e
    rw [← he] at h'
    linarith
  · have he : t + shiftUp ρ τ t = τ + t * (ρ + τ) / ρ := by
      rw [hu, abs_of_neg h]; field_simp; ring
    have hlt : t + shiftUp ρ τ t < τ := by
      rw [he]
      have : t * (ρ + τ) / ρ < 0 := div_neg_of_neg_of_pos (by nlinarith) hρ
      linarith
    have hin : |t + shiftUp ρ τ t| < ρ := by
      rw [abs_lt]
      refine ⟨?_, hlt.trans hτρ⟩
      have hnn : 0 ≤ shiftUp ρ τ t := mul_nonneg hτ (le_max_left _ _)
      linarith
    refine ⟨hin, ?_⟩
    have := shiftDown_eq hτ hτρ hin
    rw [if_neg (not_le.2 hlt), he] at this
    have e : (τ + t * (ρ + τ) / ρ - τ) * ρ / (ρ + τ) = t := by field_simp; ring
    have h' := this.trans e
    rw [← he] at h'
    linarith

/-- Up after down. -/
theorem shiftUp_shiftDown (hτ : 0 ≤ τ) (hτρ : τ < ρ) (ht : |t| < ρ) :
    |t + shiftDown ρ τ t| < ρ ∧ shiftUp ρ τ (t + shiftDown ρ τ t) = -shiftDown ρ τ t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hρ : 0 < ρ := hτ.trans_lt hτρ
  have hd : (0 : ℝ) < ρ - τ := by linarith
  have hs : (0 : ℝ) < ρ + τ := by linarith
  have he := shiftDown_eq hτ hτρ ht
  have hin : |t + shiftDown ρ τ t| < ρ := by
    rw [he, abs_lt]
    split_ifs with h
    · exact ⟨by rw [lt_div_iff₀ hd]; nlinarith, by rw [div_lt_iff₀ hd]; nlinarith⟩
    · exact ⟨by rw [lt_div_iff₀ hs]; nlinarith, by rw [div_lt_iff₀ hs]; nlinarith⟩
  refine ⟨hin, ?_⟩
  rw [shiftUp, max_eq_right (sub_nonneg.2 ((div_le_one hρ).2 hin.le)),
    eq_neg_iff_add_eq_zero]
  have key : τ * (1 - |t + shiftDown ρ τ t| / ρ) + (t + shiftDown ρ τ t) = t := by
    rw [he]
    split_ifs with h
    · rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 h) hρ.le) hd.le)]
      field_simp
      ring
    · rw [abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.2 (not_le.1 h)) hρ) hs)]
      field_simp
      ring
  linarith

end Canon.CornerSmoothing

end
