import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Squeezing the line into an interval

For `0 ≤ τ ≤ 1` the increasing map `u ↦ u / √(1 + τ u²)` is the identity for `τ = 0` and has image
in `(-1, 1)` for `τ = 1`.  Its inverse `y ↦ y / √(1 - τ y²)` is defined on a part of the line
only.  For a margin `ε > 0` it is extended to a smooth map of the whole line with positive
derivative which equals it wherever `ε ≤ 1 - τ y²`.

## Main definitions

* `StableMappingClass.TimeBounded.squeeze τ`: the squeezing map.
* `StableMappingClass.TimeBounded.stretch τ`: its inverse, with derivative `stretchSlope τ`.
* `StableMappingClass.TimeBounded.stretchExt τ ε`: the extension, with derivative
  `stretchExtSlope τ ε`.
-/

open scoped ContDiff

noncomputable section

namespace StableMappingClass.TimeBounded

/-- A smooth positive monotone function that is the identity from `1` on. -/
def softFloor (x : ℝ) : ℝ :=
  1 / 2 + (x - 1 / 2) * Real.smoothTransition (2 * x - 1)

/-- The soft floor is the identity from `1` on. -/
theorem softFloor_of_one_le {x : ℝ} (h : 1 ≤ x) : softFloor x = x := by
  rw [softFloor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The soft floor is at least one half. -/
theorem half_le_softFloor (x : ℝ) : 1 / 2 ≤ softFloor x := by
  rcases le_total x (1 / 2) with h | h
  · rw [softFloor, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · have := mul_nonneg (sub_nonneg.2 h) (Real.smoothTransition.nonneg (2 * x - 1))
    rw [softFloor]
    linarith

/-- The soft floor is smooth. -/
theorem contDiff_softFloor : ContDiff ℝ ∞ softFloor :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The soft floor is monotone. -/
theorem monotone_softFloor : Monotone softFloor := by
  intro x y hxy
  rcases le_total x (1 / 2) with hx | hx
  · rw [show softFloor x = 1 / 2 by
      rw [softFloor, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp]
    exact half_le_softFloor y
  · have h := mul_le_mul (sub_le_sub_right hxy (1 / 2))
      (Real.smoothTransition.monotone (by linarith : 2 * x - 1 ≤ 2 * y - 1))
      (Real.smoothTransition.nonneg _) (by linarith)
    simp only [softFloor]
    linarith

/-- The squeezing map. -/
def squeeze (τ u : ℝ) : ℝ :=
  u / √(1 + τ * u ^ 2)

/-- The inverse of the squeezing map; its values outside the image are not used. -/
def stretch (τ y : ℝ) : ℝ :=
  y / √(1 - τ * y ^ 2)

/-- The derivative of `stretch`. -/
def stretchSlope (τ y : ℝ) : ℝ :=
  1 / √(1 - τ * y ^ 2) + τ * y ^ 2 / ((1 - τ * y ^ 2) * √(1 - τ * y ^ 2))

variable {τ u v y ε : ℝ}

/-- Squeezing by zero is the identity. -/
@[simp] theorem squeeze_zero_left (u : ℝ) : squeeze 0 u = u := by
  simp [squeeze]

/-- Stretching by zero is the identity. -/
@[simp] theorem stretch_zero_left (y : ℝ) : stretch 0 y = y := by
  simp [stretch]

/-- Stretching by zero has slope one. -/
@[simp] theorem stretchSlope_zero_left (y : ℝ) : stretchSlope 0 y = 1 := by
  simp [stretchSlope]

/-- The radicand of the squeezing map is positive. -/
theorem one_add_mul_sq_pos (hτ : 0 ≤ τ) (u : ℝ) : 0 < 1 + τ * u ^ 2 := by
  positivity

/-- The radicand of the inverse at a squeezed point. -/
theorem one_sub_mul_squeeze_sq (hτ : 0 ≤ τ) (u : ℝ) :
    1 - τ * squeeze τ u ^ 2 = (1 + τ * u ^ 2)⁻¹ := by
  have h := one_add_mul_sq_pos hτ u
  rw [squeeze, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- Stretching undoes squeezing. -/
theorem stretch_squeeze (hτ : 0 ≤ τ) (u : ℝ) : stretch τ (squeeze τ u) = u := by
  have h := one_add_mul_sq_pos hτ u
  rw [stretch, one_sub_mul_squeeze_sq hτ, Real.sqrt_inv, div_inv_eq_mul, squeeze,
    div_mul_cancel₀]
  exact (Real.sqrt_pos.2 h).ne'

/-- Squeezing undoes stretching on the image. -/
theorem squeeze_stretch (hy : 0 < 1 - τ * y ^ 2) : squeeze τ (stretch τ y) = y := by
  have h : 1 + τ * stretch τ y ^ 2 = (1 - τ * y ^ 2)⁻¹ := by
    rw [stretch, div_pow, Real.sq_sqrt hy.le]
    field_simp
    ring
  rw [squeeze, h, Real.sqrt_inv, div_inv_eq_mul, stretch, div_mul_cancel₀]
  exact (Real.sqrt_pos.2 hy).ne'

/-- The squeezing map is strictly increasing. -/
theorem squeeze_strictMono (hτ : 0 ≤ τ) : StrictMono (squeeze τ) := by
  intro u v huv
  simp only [squeeze]
  have hu := Real.sqrt_pos.2 (one_add_mul_sq_pos hτ u)
  have hv := Real.sqrt_pos.2 (one_add_mul_sq_pos hτ v)
  rw [div_lt_div_iff₀ hu hv]
  have h : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      a * √(1 + τ * b ^ 2) < b * √(1 + τ * a ^ 2) := by
    intro a b ha hab
    have hb := ha.trans hab.le
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (one_add_mul_sq_pos hτ b).le,
      Real.sq_sqrt (one_add_mul_sq_pos hτ a).le]
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · exact h h0 huv
  · rcases le_or_gt v 0 with h1 | h1
    · have := h (neg_nonneg.2 h1) (neg_lt_neg huv)
      simp only [neg_sq, neg_mul, neg_lt_neg_iff] at this
      exact this
    · calc u * √(1 + τ * v ^ 2) < 0 := mul_neg_of_neg_of_pos h0 hv
        _ < v * √(1 + τ * u ^ 2) := mul_pos h1 hu

/-- Fully squeezed points lie in the unit interval. -/
theorem abs_squeeze_one_le (u : ℝ) : |squeeze 1 u| ≤ 1 := by
  have h := one_add_mul_sq_pos (τ := 1) zero_le_one u
  rw [squeeze, abs_div, abs_of_pos (Real.sqrt_pos.2 h), div_le_one (Real.sqrt_pos.2 h)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  linarith

/-- A squeezed point is not further from the origin. -/
theorem abs_squeeze_le (hτ : 0 ≤ τ) (u : ℝ) : |squeeze τ u| ≤ |u| := by
  have h := one_add_mul_sq_pos hτ u
  rw [squeeze, abs_div, abs_of_pos (Real.sqrt_pos.2 h)]
  refine div_le_self (abs_nonneg u) (Real.one_le_sqrt.2 ?_)
  nlinarith

/-- Between two squeezed points the radicand of the inverse is bounded below. -/
theorem inv_le_one_sub_mul_sq (hτ : 0 ≤ τ) (h1 : squeeze τ u ≤ y) (h2 : y ≤ squeeze τ v) :
    ((1 + τ * u ^ 2) * (1 + τ * v ^ 2))⁻¹ ≤ 1 - τ * y ^ 2 := by
  have hu := one_add_mul_sq_pos hτ u
  have hv := one_add_mul_sq_pos hτ v
  have hu1 : 1 ≤ 1 + τ * u ^ 2 := by nlinarith
  have hv1 : 1 ≤ 1 + τ * v ^ 2 := by nlinarith
  have hy : y ^ 2 ≤ squeeze τ u ^ 2 ∨ y ^ 2 ≤ squeeze τ v ^ 2 := by
    rcases le_total 0 y with h | h
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  rcases hy with hy | hy
  · calc ((1 + τ * u ^ 2) * (1 + τ * v ^ 2))⁻¹ ≤ (1 + τ * u ^ 2)⁻¹ :=
          inv_anti₀ hu (le_mul_of_one_le_right hu.le hv1)
      _ = 1 - τ * squeeze τ u ^ 2 := (one_sub_mul_squeeze_sq hτ u).symm
      _ ≤ 1 - τ * y ^ 2 := by nlinarith
  · calc ((1 + τ * u ^ 2) * (1 + τ * v ^ 2))⁻¹ ≤ (1 + τ * v ^ 2)⁻¹ :=
          inv_anti₀ hv (le_mul_of_one_le_left hv.le hu1)
      _ = 1 - τ * squeeze τ v ^ 2 := (one_sub_mul_squeeze_sq hτ v).symm
      _ ≤ 1 - τ * y ^ 2 := by nlinarith

/-- Between two squeezed points the radicand of the inverse is positive. -/
theorem one_sub_mul_sq_pos (hτ : 0 ≤ τ) (h1 : squeeze τ u ≤ y) (h2 : y ≤ squeeze τ v) :
    0 < 1 - τ * y ^ 2 :=
  lt_of_lt_of_le (inv_pos.2 (mul_pos (one_add_mul_sq_pos hτ u) (one_add_mul_sq_pos hτ v)))
    (inv_le_one_sub_mul_sq hτ h1 h2)

/-- The radicand of the extension. -/
def stretchRadicand (τ ε y : ℝ) : ℝ :=
  ε * softFloor ((1 - τ * y ^ 2) / ε)

/-- The extension of `stretch` to the line with the margin `ε`. -/
def stretchExt (τ ε y : ℝ) : ℝ :=
  y / √(stretchRadicand τ ε y)

/-- The derivative of the extension. -/
def stretchExtSlope (τ ε y : ℝ) : ℝ :=
  1 / √(stretchRadicand τ ε y) + deriv softFloor ((1 - τ * y ^ 2) / ε) * (τ * y ^ 2) /
    (stretchRadicand τ ε y * √(stretchRadicand τ ε y))

/-- The radicand of the extension is positive. -/
theorem stretchRadicand_pos (hε : 0 < ε) : 0 < stretchRadicand τ ε y :=
  mul_pos hε (lt_of_lt_of_le (by norm_num) (half_le_softFloor _))

/-- The derivative of the extension. -/
theorem hasDerivAt_stretchExt (hε : 0 < ε) :
    HasDerivAt (stretchExt τ ε) (stretchExtSlope τ ε y) y := by
  have hm := ((contDiff_softFloor.differentiable (by simp))
    ((1 - τ * y ^ 2) / ε)).hasDerivAt
  have hR : HasDerivAt (stretchRadicand τ ε)
      (ε * (deriv softFloor ((1 - τ * y ^ 2) / ε) * (-(τ * (2 * y)) / ε))) y := by
    have hi : HasDerivAt (fun y => (1 - τ * y ^ 2) / ε) (-(τ * (2 * y)) / ε) y := by
      refine ((((hasDerivAt_pow 2 y).const_mul τ).const_sub 1).div_const ε).congr_deriv ?_
      simp
    exact (hm.comp y hi).const_mul ε
  have hp := stretchRadicand_pos (τ := τ) (y := y) hε
  have hs := Real.sqrt_pos.2 hp
  refine ((hasDerivAt_id y).div (hR.sqrt hp.ne') hs.ne').congr_deriv ?_
  simp only [stretchExtSlope, id_eq, Real.sq_sqrt hp.le]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- The extension has positive slope. -/
theorem stretchExtSlope_pos (hτ : 0 ≤ τ) (hε : 0 < ε) : 0 < stretchExtSlope τ ε y := by
  have hp := stretchRadicand_pos (τ := τ) (y := y) hε
  have hd := monotone_softFloor.deriv_nonneg (x := (1 - τ * y ^ 2) / ε)
  rw [stretchExtSlope]
  positivity

/-- The extension agrees with the inverse above the margin. -/
theorem stretchExt_eq (hε : 0 < ε) (h : ε ≤ 1 - τ * y ^ 2) : stretchExt τ ε y = stretch τ y := by
  rw [stretchExt, stretch, stretchRadicand, softFloor_of_one_le ((one_le_div hε).2 h),
    mul_div_cancel₀ _ hε.ne']

/-- Above the margin the slope of the extension is that of the inverse. -/
theorem stretchExtSlope_eq (hε : 0 < ε) (h : ε ≤ 1 - τ * y ^ 2) :
    stretchExtSlope τ ε y = stretchSlope τ y := by
  have hx : 1 ≤ (1 - τ * y ^ 2) / ε := (one_le_div hε).2 h
  have hd : deriv softFloor ((1 - τ * y ^ 2) / ε) = 1 := by
    have hu := (uniqueDiffOn_Ici (1 : ℝ)) ((1 - τ * y ^ 2) / ε) hx
    rw [← (contDiff_softFloor.differentiable (by simp) _).derivWithin hu,
      derivWithin_congr (f₁ := softFloor) (f := id) (s := Set.Ici 1)
          (fun x hx' => softFloor_of_one_le hx')
        (softFloor_of_one_le hx)]
    exact derivWithin_id _ _ hu
  rw [stretchExtSlope, hd, stretchRadicand, softFloor_of_one_le hx, mul_div_cancel₀ _ hε.ne',
    one_mul, stretchSlope]

/-- The extension depends smoothly on the parameters. -/
theorem contDiff_stretchExt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T e : V → ℝ} (hT : ContDiff ℝ ∞ T) (he : ContDiff ℝ ∞ e) (hpos : ∀ x, 0 < e x) :
    ContDiff ℝ ∞ fun p : ℝ × V => stretchExt (T p.2) (e p.2) p.1 := by
  have hR : ContDiff ℝ ∞ fun p : ℝ × V => stretchRadicand (T p.2) (e p.2) p.1 :=
    (he.comp contDiff_snd).mul (contDiff_softFloor.comp
      ((contDiff_const.sub ((hT.comp contDiff_snd).mul (contDiff_fst.pow 2))).div
        (he.comp contDiff_snd) fun p => (hpos p.2).ne'))
  exact contDiff_fst.div (hR.sqrt fun p => (stretchRadicand_pos (hpos p.2)).ne')
    fun p => (Real.sqrt_pos.2 (stretchRadicand_pos (hpos p.2))).ne'

/-- The squeezing map depends smoothly on the parameters. -/
theorem contDiff_squeeze {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T f : V → ℝ} (hT : ContDiff ℝ ∞ T) (h0 : ∀ x, 0 ≤ T x) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => squeeze (T x) (f x) :=
  hf.div (((contDiff_const.add (hT.mul (hf.pow 2))).sqrt
      fun x => (one_add_mul_sq_pos (h0 x) _).ne'))
    fun x => (Real.sqrt_pos.2 (one_add_mul_sq_pos (h0 x) _)).ne'

end StableMappingClass.TimeBounded
