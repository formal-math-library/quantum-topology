/-
A parametrisation of the standard cap, read in a chart of an edge of the strip.
-/
import Canon.Lemmas.Skein.CapProfile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The cap arc

The standard cap of the state exchange relation of stated skein modules stands over the curve
`x₁² + 2 * smoothTransition (2 - x₀) = 1` of the half-plane `{x₀ ≥ 0}`: two half-lines `x₁ = 1`
and `x₁ = -1` where `x₀ ≥ 2`, joined by an arc that turns back at the point `(3/2, 0)`.  Under
the map `(x₀, x₁) ↦ (1 / (1 + x₀), (1 - x₁) / 2)` the half-plane becomes the part `0 < x ≤ 1` of
the strip `[0, 1] × ℝ`, and the curve becomes an arc that leaves the edge `x = 0` at the point
`(0, 0)`, runs along the line `y = 0` as far as `x = 1/3`, turns back at the point `(2/5, 1/2)`
and returns along the line `y = 1` to the point `(0, 1)`.

This file parametrises that arc by `t ∈ [0, 1]`: the first coordinate is `8/5 * t * (1 - t)`,
and the second coordinate is read off from the parametrisation `p ↦ (3/2 + p², capCoord p)` of
the standard cap (`Skein.capCoord`).

## Main definitions and statements

* `Skein.capArcX`, `Skein.capArcY`: the two coordinates of the arc.
* `Skein.OnCapArc x y`: the point `(x, y)` lies on the arc, by an equation.
* `Skein.exists_capArc_iff`: the arc is the set of the points with `0 ≤ x` and `OnCapArc x y`.
* `Skein.contDiffOn_capArcY`: the second coordinate is smooth on `[0, 1]`.
* `Skein.capArcY_one_sub`, `Skein.capArcY_lt_half`, `Skein.half_lt_capArcY`: the arc is
  symmetric about the line `y = 1/2`, which it crosses only at its turning point.
* `Skein.exists_hasDerivAt_capArcY_half`: at the turning point the second coordinate has a
  positive derivative.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-- The first coordinate `8/5 * t * (1 - t)` of the cap arc: it vanishes at `t = 0` and at
`t = 1` and takes its largest value `2/5` at `t = 1/2`. -/
def capArcX (t : ℝ) : ℝ :=
  8 / 5 * (t * (1 - t))

/-- The parameter `(1 - 2 t) / √(capArcX t)` of the point of the cap arc at the time `t`, in the
parametrisation `p ↦ (3/2 + p², capCoord p)` of the standard cap. -/
def capArcParam (t : ℝ) : ℝ :=
  (1 - 2 * t) / Real.sqrt (capArcX t)

/-- The second coordinate of the cap arc: it is `0` on the first straight part of the arc, where
`capArcX t ≤ 1/3` and `t ≤ 1/2`, it is `1` on the last straight part, where `capArcX t ≤ 1/3`
and `1/2 < t`, and in between it is `(1 - capCoord p) / 2` for the parameter `p` of the point in
the standard cap. -/
def capArcY (t : ℝ) : ℝ :=
  if capArcX t ≤ 1 / 3 then (if t ≤ 1 / 2 then 0 else 1)
  else (1 - capCoord (capArcParam t)) / 2

/-- The first coordinate of the cap arc is at most `2/5`. -/
theorem capArcX_le (t : ℝ) : capArcX t ≤ 2 / 5 := by
  unfold capArcX
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- The first coordinate of the cap arc is nonnegative on `[0, 1]`. -/
theorem capArcX_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ capArcX t :=
  mul_nonneg (by norm_num) (mul_nonneg ht.1 (by linarith [ht.2]))

/-- The first coordinate of the cap arc is positive on `(0, 1)`. -/
theorem capArcX_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < capArcX t :=
  mul_pos (by norm_num) (mul_pos ht.1 (by linarith [ht.2]))

/-- The first coordinate of the cap arc vanishes exactly at `t = 0` and at `t = 1`. -/
theorem capArcX_eq_zero_iff {t : ℝ} : capArcX t = 0 ↔ t = 0 ∨ t = 1 := by
  unfold capArcX
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · norm_num at h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- The first coordinate of the cap arc at `t = 0` is `0`. -/
theorem capArcX_zero : capArcX 0 = 0 :=
  capArcX_eq_zero_iff.2 (Or.inl rfl)

/-- The first coordinate of the cap arc at `t = 1` is `0`. -/
theorem capArcX_one : capArcX 1 = 0 :=
  capArcX_eq_zero_iff.2 (Or.inr rfl)

/-- The derivative of the first coordinate of the cap arc is `8/5 * (1 - 2 t)`. -/
theorem hasDerivAt_capArcX (t : ℝ) : HasDerivAt capArcX (8 / 5 * (1 - 2 * t)) t := by
  have a1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
  have h : HasDerivAt capArcX (8 / 5 * (1 * (1 - t) + t * -1)) t :=
    (a1.mul (a1.const_sub 1)).const_mul (8 / 5 : ℝ)
  have e : (8 : ℝ) / 5 * (1 * (1 - t) + t * -1) = 8 / 5 * (1 - 2 * t) := by ring
  rwa [e] at h

/-- The first coordinate of the cap arc is symmetric under `t ↦ 1 - t`. -/
theorem capArcX_one_sub (t : ℝ) : capArcX (1 - t) = capArcX t := by
  unfold capArcX
  ring

/-- Where `t ≤ 1/4` or `3/4 ≤ t` the first coordinate of the cap arc is at most `1/3`. -/
theorem capArcX_le_third {t : ℝ} (ht : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : capArcX t ≤ 1 / 3 := by
  unfold capArcX
  rcases ht with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 3 / 4 - t)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ t - 1 / 4)]

/-- The parameter in the standard cap changes sign under `t ↦ 1 - t`. -/
theorem capArcParam_one_sub (t : ℝ) : capArcParam (1 - t) = -capArcParam t := by
  unfold capArcParam
  rw [capArcX_one_sub, ← neg_div]
  congr 1
  ring

/-- The square of the parameter in the standard cap is `1 / capArcX t - 5/2`. -/
theorem capArcParam_sq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    capArcParam t ^ 2 = 1 / capArcX t - 5 / 2 := by
  have hX := capArcX_pos ht
  rw [capArcParam, div_pow, Real.sq_sqrt hX.le, eq_sub_iff_add_eq, div_add' _ _ _ hX.ne',
    div_left_inj' hX.ne']
  unfold capArcX
  ring

/-- The parameter in the standard cap is positive for `0 < t < 1/2`. -/
theorem capArcParam_pos {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) : 0 < capArcParam t :=
  div_pos (by linarith) (Real.sqrt_pos.2 (capArcX_pos ⟨ht0, by linarith⟩))

/-- The parameter in the standard cap vanishes at `t = 1/2`. -/
theorem capArcParam_half : capArcParam (1 / 2) = 0 := by
  unfold capArcParam
  norm_num

/-- The second coordinate of the cap arc at `t = 0` is `0`. -/
theorem capArcY_zero : capArcY 0 = 0 := by
  have h : capArcX 0 ≤ 1 / 3 := capArcX_le_third (Or.inl (by norm_num))
  rw [capArcY, if_pos h, if_pos (by norm_num)]

/-- The second coordinate of the cap arc at `t = 1` is `1`. -/
theorem capArcY_one : capArcY 1 = 1 := by
  have h : capArcX 1 ≤ 1 / 3 := capArcX_le_third (Or.inr (by norm_num))
  rw [capArcY, if_pos h, if_neg (by norm_num)]

/-- On the first straight part of the cap arc the second coordinate is `0`. -/
theorem capArcY_of_le {t : ℝ} (hX : capArcX t ≤ 1 / 3) (ht : t ≤ 1 / 2) : capArcY t = 0 := by
  rw [capArcY, if_pos hX, if_pos ht]

/-- On the last straight part of the cap arc the second coordinate is `1`. -/
theorem capArcY_of_lt {t : ℝ} (hX : capArcX t ≤ 1 / 3) (ht : 1 / 2 < t) : capArcY t = 1 := by
  rw [capArcY, if_pos hX, if_neg (not_le.2 ht)]

/-- **The cap arc in the parametrisation of the standard cap.**  For `0 < t < 1` the point of
the cap arc at the time `t` has the second coordinate `(1 - capCoord p) / 2`, where `p` is its
parameter in the standard cap. -/
theorem one_sub_two_mul_capArcY {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 - 2 * capArcY t = capCoord (capArcParam t) := by
  by_cases hX : capArcX t ≤ 1 / 3
  · have hpos := capArcX_pos ht
    have hsq : 1 / 2 ≤ capArcParam t ^ 2 := by
      rw [capArcParam_sq ht, le_sub_iff_add_le, le_div_iff₀ hpos]
      linarith
    have hne : t ≠ 1 / 2 := by
      rintro rfl
      unfold capArcX at hX
      norm_num at hX
    rcases lt_or_gt_of_ne hne with h | h
    · rw [capArcY_of_le hX h.le, capCoord_eq_one (capArcParam_pos ht.1 h) hsq]
      norm_num
    · have hneg : capArcParam t < 0 := by
        have h1 := capArcParam_pos (t := 1 - t) (by linarith [ht.2]) (by linarith)
        rw [capArcParam_one_sub] at h1
        linarith
      rw [capArcY_of_lt hX h, capCoord_eq_neg_one hneg hsq]
      norm_num
  · rw [capArcY, if_neg hX]
    ring

/-- The cap arc is symmetric about the line `y = 1/2`. -/
theorem capArcY_one_sub (t : ℝ) : capArcY (1 - t) = 1 - capArcY t := by
  by_cases hX : capArcX t ≤ 1 / 3
  · have hX' : capArcX (1 - t) ≤ 1 / 3 := by rwa [capArcX_one_sub]
    have hne : t ≠ 1 / 2 := by
      rintro rfl
      unfold capArcX at hX
      norm_num at hX
    rcases lt_or_gt_of_ne hne with h | h
    · rw [capArcY_of_le hX h.le, capArcY_of_lt hX' (by linarith)]
      norm_num
    · rw [capArcY_of_lt hX h, capArcY_of_le hX' (by linarith)]
      norm_num
  · have hX' : ¬capArcX (1 - t) ≤ 1 / 3 := by rwa [capArcX_one_sub]
    rw [capArcY, if_neg hX', capArcY, if_neg hX, capArcParam_one_sub, capCoord_neg]
    ring

/-- Before its turning point the cap arc lies below the line `y = 1/2`. -/
theorem capArcY_lt_half {t : ℝ} (ht : t < 1 / 2) : capArcY t < 1 / 2 := by
  by_cases hX : capArcX t ≤ 1 / 3
  · rw [capArcY_of_le hX ht.le]
    norm_num
  · rw [capArcY, if_neg hX]
    have hpos : 0 < capArcX t := by linarith [not_le.1 hX]
    have h : 0 < capCoord (capArcParam t) :=
      capCoord_pos (div_pos (by linarith) (Real.sqrt_pos.2 hpos))
    linarith

/-- After its turning point the cap arc lies above the line `y = 1/2`. -/
theorem half_lt_capArcY {t : ℝ} (ht : 1 / 2 < t) : 1 / 2 < capArcY t := by
  have h := capArcY_lt_half (t := 1 - t) (by linarith)
  rw [capArcY_one_sub] at h
  linarith

/-- At its turning point the cap arc meets the line `y = 1/2`. -/
theorem capArcY_half : capArcY (1 / 2) = 1 / 2 := by
  have h := capArcY_one_sub (1 / 2)
  norm_num at h
  linarith

/-- The cap arc does not pass twice through a point. -/
theorem capArc_injective {t t' : ℝ} (hX : capArcX t = capArcX t') (hY : capArcY t = capArcY t') :
    t = t' := by
  unfold capArcX at hX
  have h : (t - t') * (1 - t - t') = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · have e : t' = 1 - t := by linarith
    rw [e, capArcY_one_sub] at hY
    have hY' : capArcY t = 1 / 2 := by linarith
    rcases lt_trichotomy t (1 / 2) with h1 | h1 | h1
    · linarith [capArcY_lt_half h1]
    · linarith
    · linarith [half_lt_capArcY h1]

/-- The second coordinate of the cap arc lies in `[0, 1]`. -/
theorem capArcY_mem_Icc (t : ℝ) : capArcY t ∈ Icc (0 : ℝ) 1 := by
  by_cases hX : capArcX t ≤ 1 / 3
  · rw [capArcY, if_pos hX]
    split_ifs <;> norm_num
  · rw [capArcY, if_neg hX]
    have h := capCoord_sq (capArcParam t)
    have h1 := capProfile_le_one (capArcParam t ^ 2)
    have h2 : |capCoord (capArcParam t)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith
    rw [abs_le] at h2
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- The second coordinate of the cap arc is smooth on `[0, 1]`: near the two end points it is
constant, and inside it is a composition of smooth functions. -/
theorem contDiffOn_capArcY : ContDiffOn ℝ ∞ capArcY (Icc 0 1) := by
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | h0
  · have he : capArcY =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      have ht' : t < 1 / 4 := ht
      exact capArcY_of_le (capArcX_le_third (Or.inl ht'.le)) (by linarith)
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  rcases eq_or_lt_of_le ht₀.2 with rfl | h1
  · have he : capArcY =ᶠ[nhds 1] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)] with t ht
      have ht' : 3 / 4 < t := ht
      exact capArcY_of_lt (capArcX_le_third (Or.inr ht'.le)) (by linarith)
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  · have he : capArcY =ᶠ[nhds t₀] fun t => (1 - capCoord (capArcParam t)) / 2 := by
      filter_upwards [Ioo_mem_nhds h0 h1] with t ht
      have := one_sub_two_mul_capArcY ht
      linarith
    have hX : ContDiffAt ℝ ∞ capArcX t₀ := by
      unfold capArcX
      exact ContDiff.contDiffAt (by fun_prop)
    have hp : ContDiffAt ℝ ∞ capArcParam t₀ := by
      unfold capArcParam
      exact (ContDiff.contDiffAt (by fun_prop)).div (hX.sqrt (capArcX_pos ⟨h0, h1⟩).ne')
        (Real.sqrt_pos.2 (capArcX_pos ⟨h0, h1⟩)).ne'
    have hF : ContDiffAt ℝ ∞ (fun t => (1 - capCoord (capArcParam t)) / 2) t₀ :=
      (contDiffAt_const.sub (contDiff_capCoord.contDiffAt.comp t₀ hp)).div_const 2
    exact (hF.congr_of_eventuallyEq he).contDiffWithinAt

/-- At the turning point `t = 1/2` the second coordinate of the cap arc has a positive
derivative. -/
theorem exists_hasDerivAt_capArcY_half : ∃ d : ℝ, 0 < d ∧ HasDerivAt capArcY d (1 / 2) := by
  have hX0 : capArcX (1 / 2) = 2 / 5 := by
    unfold capArcX
    norm_num
  have hs0 : 0 < Real.sqrt (2 / 5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hX : HasDerivAt capArcX (8 / 5 * (1 * (1 - 1 / 2) + 1 / 2 * -1)) (1 / 2) := by
    have a1 : HasDerivAt (fun s : ℝ => s) 1 (1 / 2 : ℝ) := hasDerivAt_id' _
    exact ((a1.mul (a1.const_sub 1)).const_mul (8 / 5 : ℝ))
  have hs := hX.sqrt (by rw [hX0]; norm_num)
  have hn : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-(2 * 1)) (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 1
  have hp := hn.div hs (by rw [hX0]; exact hs0.ne')
  have hc : HasDerivAt capCoord 2 (capArcParam (1 / 2)) := by
    rw [capArcParam_half, ← deriv_capCoord_zero]
    exact ((contDiff_capCoord.differentiable (by simp)) 0).hasDerivAt
  have hcomp := hc.comp (1 / 2 : ℝ) (hp : HasDerivAt capArcParam _ (1 / 2))
  have hF := (hcomp.const_sub 1).div_const 2
  have he : capArcY =ᶠ[nhds (1 / 2)] fun t => (1 - capCoord (capArcParam t)) / 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    have := one_sub_two_mul_capArcY ht
    linarith
  refine ⟨_, ?_, hF.congr_of_eventuallyEq he⟩
  rw [hX0]
  have e0 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
  rw [e0, zero_mul, sub_zero]
  have e : -(2 * (-(2 * 1) * Real.sqrt (2 / 5) / Real.sqrt (2 / 5) ^ 2)) / 2 =
      2 * (Real.sqrt (2 / 5) / Real.sqrt (2 / 5) ^ 2) := by ring
  rw [e]
  positivity

/-- **The equation of the cap arc.**  For `0 < t < 1` the point `(x, y)` of the cap arc at the
time `t` satisfies `(1 - 2 y)² + 2 * smoothTransition (2 - (1 - x) / x) = 1`: this is the
equation of the standard cap in the coordinates `x₀ = (1 - x) / x`, `x₁ = 1 - 2 y`. -/
theorem capArc_equation {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - 2 * capArcY t) * (1 - 2 * capArcY t) +
      2 * Real.smoothTransition (2 - (1 - capArcX t) / capArcX t) = 1 := by
  have hX := capArcX_pos ht
  have h := capCoord_sq (capArcParam t)
  rw [capArcParam_sq ht, capProfile, ← one_sub_two_mul_capArcY ht] at h
  have e : (1 : ℝ) / 2 - (1 / capArcX t - 5 / 2) = 2 - (1 - capArcX t) / capArcX t := by
    field_simp
    ring
  rw [e] at h
  linarith [h, sq (1 - 2 * capArcY t)]

/-- The point `(x, y)` satisfies the equation of the cap arc: either it lies on one of the two
straight parts, `x ≤ 1/3` and `y = 0` or `y = 1`, or `1/4 ≤ x` and
`(1 - 2 y)² + 2 * smoothTransition (2 - (1 - x) / x) = 1`.  Where `1/4 ≤ x ≤ 1/3` the two
conditions agree. -/
def OnCapArc (x y : ℝ) : Prop :=
  (x ≤ 1 / 3 ∧ (y = 0 ∨ y = 1)) ∨
    (1 / 4 ≤ x ∧ (1 - 2 * y) * (1 - 2 * y) + 2 * Real.smoothTransition (2 - (1 - x) / x) = 1)

/-- A point that satisfies the equation of the cap arc has `x ≤ 2/5`. -/
theorem OnCapArc.le {x y : ℝ} (h : OnCapArc x y) : x ≤ 2 / 5 := by
  rcases h with ⟨h, -⟩ | ⟨h4, h⟩
  · linarith
  · by_contra hx
    have hx' : 2 / 5 < x := not_le.1 hx
    have hδ : (1 - x) / x - 3 / 2 < 0 := by
      rw [sub_neg, div_lt_iff₀ (by linarith)]
      linarith
    have h1 := capProfile_neg hδ
    rw [capProfile] at h1
    have e : (1 : ℝ) / 2 - ((1 - x) / x - 3 / 2) = 2 - (1 - x) / x := by ring
    rw [e] at h1
    nlinarith [mul_self_nonneg (1 - 2 * y)]

/-- A point with `x ≤ 1/3` that satisfies the equation of the cap arc lies on one of its two
straight parts. -/
theorem OnCapArc.eq_zero_or_eq_one {x y : ℝ} (h : OnCapArc x y) (hx : x ≤ 1 / 3) :
    y = 0 ∨ y = 1 := by
  rcases h with ⟨-, h⟩ | ⟨h4, h⟩
  · exact h
  · have h0 : Real.smoothTransition (2 - (1 - x) / x) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, le_div_iff₀ (by linarith)]
      linarith
    rw [h0] at h
    have h1 : (1 - 2 * y - 1) * (1 - 2 * y + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- A point with `1/4 ≤ x` that satisfies the equation of the cap arc satisfies the equation
of the standard cap in the coordinates `x₀ = (1 - x) / x`, `x₁ = 1 - 2 y`. -/
theorem OnCapArc.equation {x y : ℝ} (h : OnCapArc x y) (hx : 1 / 4 ≤ x) :
    (1 - 2 * y) * (1 - 2 * y) + 2 * Real.smoothTransition (2 - (1 - x) / x) = 1 := by
  rcases h with ⟨h3, h⟩ | ⟨-, h⟩
  · have h0 : Real.smoothTransition (2 - (1 - x) / x) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, le_div_iff₀ (by linarith)]
      linarith
    rw [h0]
    rcases h with rfl | rfl <;> norm_num
  · exact h

/-- A point that satisfies the equation of the cap arc has `0 ≤ y ≤ 1`. -/
theorem OnCapArc.mem_Icc {x y : ℝ} (h : OnCapArc x y) : y ∈ Icc (0 : ℝ) 1 := by
  rcases h with ⟨-, rfl | rfl⟩ | ⟨h4, h⟩
  · norm_num
  · norm_num
  · have h0 := Real.smoothTransition.nonneg (2 - (1 - x) / x)
    have h1 : (1 - 2 * y) * (1 - 2 * y) ≤ 1 := by linarith
    have h2 := abs_le_one_iff_mul_self_le_one.2 h1
    rw [abs_le] at h2
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- For `0 ≤ x ≤ 2/5` the time `(1 - √(1 - 5/2 x)) / 2` lies in `[0, 1/2]`, and the cap arc
has the first coordinate `x` at this time. -/
theorem capArcX_sqrt {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 2 / 5) :
    (1 - Real.sqrt (1 - 5 / 2 * x)) / 2 ∈ Icc (0 : ℝ) (1 / 2) ∧
      capArcX ((1 - Real.sqrt (1 - 5 / 2 * x)) / 2) = x := by
  have ha : (0 : ℝ) ≤ 1 - 5 / 2 * x := by linarith
  have hs := Real.sqrt_nonneg (1 - 5 / 2 * x)
  have hsq := Real.sq_sqrt ha
  have hs1 : Real.sqrt (1 - 5 / 2 * x) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  unfold capArcX
  nlinarith

/-- **The cap arc as a set.**  The points `(capArcX t, capArcY t)`, `0 ≤ t ≤ 1`, are exactly
the points `(x, y)` with `0 ≤ x` that satisfy the equation of the cap arc. -/
theorem exists_capArc_iff (x y : ℝ) :
    (∃ t ∈ Icc (0 : ℝ) 1, x = capArcX t ∧ y = capArcY t) ↔ 0 ≤ x ∧ OnCapArc x y := by
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩
    refine ⟨capArcX_nonneg ht, ?_⟩
    by_cases hX : capArcX t ≤ 1 / 3
    · left
      refine ⟨hX, ?_⟩
      rw [capArcY, if_pos hX]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · right
      have hpos : 0 < capArcX t := by linarith [not_le.1 hX]
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
        · rintro rfl
          exact hpos.ne' (capArcX_eq_zero_iff.2 (Or.inl rfl))
        · rintro rfl
          exact hpos.ne' (capArcX_eq_zero_iff.2 (Or.inr rfl))
      exact ⟨by linarith [not_le.1 hX], capArc_equation ht'⟩
  · rintro ⟨h0, h⟩
    have hx := h.le
    obtain ⟨ht, hXt⟩ := capArcX_sqrt h0 hx
    set t := (1 - Real.sqrt (1 - 5 / 2 * x)) / 2 with ht_def
    have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hmem' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    by_cases hx3 : x ≤ 1 / 3
    · have hXt' : capArcX t ≤ 1 / 3 := by rwa [hXt]
      rcases h.eq_zero_or_eq_one hx3 with rfl | rfl
      · exact ⟨t, hmem, hXt.symm, (capArcY_of_le hXt' ht.2).symm⟩
      · refine ⟨1 - t, hmem', by rw [capArcX_one_sub, hXt], ?_⟩
        rw [capArcY_one_sub, capArcY_of_le hXt' ht.2]
        norm_num
    · have hx3' : 1 / 3 < x := not_le.1 hx3
      have heq : (1 - 2 * y) * (1 - 2 * y) +
          2 * Real.smoothTransition (2 - (1 - x) / x) = 1 := by
        rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hx3
        · exact h
      have ht0 : 0 < t := by
        refine lt_of_le_of_ne ht.1 ?_
        intro e
        rw [← e] at hXt
        have := capArcX_eq_zero_iff.2 (Or.inl rfl)
        linarith
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, by linarith [ht.2]⟩
      have hcap := capArc_equation htI
      rw [hXt] at hcap
      have hnn : 0 ≤ 1 - 2 * capArcY t := by
        rw [one_sub_two_mul_capArcY htI]
        rcases eq_or_lt_of_le ht.2 with e | hlt
        · rw [e, capArcParam_half, capCoord_zero]
        · exact (capCoord_pos (capArcParam_pos ht0 hlt)).le
      have hsq : (1 - 2 * y) * (1 - 2 * y) = (1 - 2 * capArcY t) * (1 - 2 * capArcY t) := by
        linarith
      rcases le_or_gt 0 (1 - 2 * y) with hy | hy
      · refine ⟨t, hmem, hXt.symm, ?_⟩
        have := (mul_self_inj hy hnn).1 hsq
        linarith
      · refine ⟨1 - t, hmem', by rw [capArcX_one_sub, hXt], ?_⟩
        have hsq' : (-(1 - 2 * y)) * (-(1 - 2 * y)) =
            (1 - 2 * capArcY t) * (1 - 2 * capArcY t) := by linarith
        have := (mul_self_inj (by linarith) hnn).1 hsq'
        rw [capArcY_one_sub]
        linarith

end Skein
