/-
The circles of the curve `Φ₄` and of the loop around the right hole, and the crossings of two loops
on the way to them.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.LoopPolar
import Canon.Lemmas.Skein.TwicePuncturedDisc.SideBand

/-!
# Two circles in the twice-punctured disc

The curve `Φ₄` lies over the circle of radius `39 / 16` about `(-3 / 2, 0)`, written here in polar
form about the centre `(-2, 0)` of the left hole, and the loop around the right hole over the
circle of radius `7 / 4` about `(2, 0)`.  This file compares the points at the height `4 / 5` of
the plane of two loops around the holes which are moved to the two circles along rays.

## Main definitions and results

* `Skein.TwicePuncturedDisc.leftRadius`: the polar form of the circle of the curve `Φ₄`.
* `Skein.TwicePuncturedDisc.ne_of_right_segment`, `Skein.TwicePuncturedDisc.ne_of_left_segment`:
  the moving loops do not cross at the height `4 / 5` of the plane.
* `Skein.TwicePuncturedDisc.one_lt_abs_of_circles`: the crossings of the two circles.
-/

open scoped ContDiff
open Real Set TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The circle about the left hole in polar form -/

/-- The distance from the centre `(-2, 0)` of the left hole to the circle of radius `39 / 16` about
`(-3 / 2, 0)` in the direction of angle `θ`. -/
def leftRadius (θ : ℝ) : ℝ :=
  (cos θ + √(cos θ ^ 2 - 1 + (39 / 8) ^ 2)) / 2

/-- The equation of the circle in polar form. -/
theorem leftRadius_sq (θ : ℝ) :
    leftRadius θ ^ 2 - leftRadius θ * cos θ + 1 / 4 = (39 / 16) ^ 2 := by
  have h := Real.sq_sqrt (by nlinarith [sq_nonneg (cos θ)] : 0 ≤ cos θ ^ 2 - 1 + (39 / 8) ^ 2)
  unfold leftRadius
  linear_combination h / 4

/-- The radius is smooth. -/
theorem contDiff_leftRadius : ContDiff ℝ ∞ leftRadius :=
  (contDiff_cos.add (((contDiff_cos.pow 2).sub contDiff_const).add contDiff_const |>.sqrt
    fun θ => by nlinarith [sq_nonneg (cos θ)])).div_const 2

/-- The radius lies between `1` and `3`. -/
theorem leftRadius_mem (θ : ℝ) : 1 < leftRadius θ ∧ leftRadius θ < 3 := by
  have h := leftRadius_sq θ
  have h1 : 0 < leftRadius θ := by
    have h2 : |cos θ| < √(cos θ ^ 2 - 1 + (39 / 8) ^ 2) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [sq_abs]
      linarith
    unfold leftRadius
    linarith [neg_abs_le (cos θ)]
  constructor <;> nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- A positive number which satisfies the equation of the circle is the radius. -/
theorem eq_leftRadius {r θ : ℝ} (hr : 0 < r) (h : r ^ 2 - r * cos θ + 1 / 4 = (39 / 16) ^ 2) :
    r = leftRadius θ := by
  have h1 := leftRadius_sq θ
  have h2 := (leftRadius_mem θ).1
  have h3 : (r - leftRadius θ) * (r + leftRadius θ - cos θ) = 0 := by linear_combination h - h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · linarith [cos_le_one θ]

/-- The points of the circle lie in the interior of the twice-punctured disc. -/
theorem leftRadius_mem_interior (θ : ℝ) :
    !₂[-2 + leftRadius θ * cos θ, leftRadius θ * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := leftRadius_sq θ
  have hcs := sin_sq_add_cos_sq θ
  have hsq : (leftRadius θ * cos θ) ^ 2 + (leftRadius θ * sin θ) ^ 2 = leftRadius θ ^ 2 := by
    linear_combination leftRadius θ ^ 2 * hcs
  have h1 : (leftRadius θ * cos θ - 1 / 2) ^ 2 ≤ (39 / 16) ^ 2 := by
    nlinarith [sq_nonneg (leftRadius θ * sin θ)]
  have h2 := abs_le.1 (abs_le_of_sq_le_sq h1 (by norm_num))
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · linarith
  · linarith [one_lt_pow₀ (leftRadius_mem θ).1 two_ne_zero]
  · linarith

/-! ### Crossings at the height `4 / 5` -/

/-- **The loop around the right hole on its way to the circle.**  Let `(2 + ρ c, ρ s)` be a point of
the image of the first lift and `σ` a radius between `ρ` and `7 / 4`.  The point
`(2 + σ c, σ s)` is not a point of the image of the second lift at the height `4 / 5`. -/
theorem ne_of_right_segment {ρ c s σ u : ℝ} (hcs : s ^ 2 + c ^ 2 = 1) (hρ : 0 < ρ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hσ : σ = (1 - u) * ρ + u * (7 / 4))
    (hY : -2 < 2 + ρ * c) (hY' : 2 + ρ * c ≤ 2 → 0 < ρ * s → ρ * s ≤ 4 / 5 →
      2 + ρ * c + 3 / 4 * (ρ * s) < 1 / 8)
    (hX : 2 + σ * c < 2) (hX' : -2 ≤ 2 + σ * c → -(2 + σ * c) + 3 / 4 * (4 / 5) < 1 / 8) :
    σ * s ≠ 4 / 5 := by
  intro hs
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hσ0 : 0 < σ := by
    rw [hσ]
    exact convex_Ioi (0 : ℝ) hρ (by norm_num : (0 : ℝ) < 7 / 4) hu1 hu.1 (sub_add_cancel 1 u)
  have hc : c < 0 := by
    by_contra hcon
    linarith [mul_nonneg hσ0.le (not_lt.1 hcon)]
  have hs0 : 0 < s := by
    by_contra hcon
    linarith [mul_nonneg hσ0.le (by linarith : 0 ≤ -s)]
  have hσc : σ * c = (1 - u) * (ρ * c) + u * (7 / 4 * c) := by
    rw [hσ]
    ring
  have hσ2 : -2 ≤ 2 + σ * c := by
    have hc1 : -1 ≤ c := by linarith [sq_nonneg s, sq_nonneg (c + 1)]
    rw [hσc]
    linarith [mul_nonneg hu1 (by linarith : 0 ≤ ρ * c + 4), mul_nonneg hu.1
      (by linarith : 0 ≤ 7 / 4 * c + 4)]
  have hx := hX' hσ2
  have hsq : (σ * c) ^ 2 + (σ * s) ^ 2 = σ ^ 2 := by linear_combination σ ^ 2 * hcs
  have hσ74 : σ < 7 / 4 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← hsq, hs]
    nlinarith
  have hρσ : ρ ≤ σ := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : u * (7 / 4 - ρ) < 0 := by linarith
    have h2 : ρ ≤ 7 / 4 := by
      by_contra h3
      linarith [mul_nonneg hu1 (by linarith : 0 ≤ ρ - 7 / 4)]
    linarith [mul_nonneg hu.1 (sub_nonneg.2 h2)]
  have h1 : σ * c ≤ ρ * c := mul_le_mul_of_nonpos_right hρσ hc.le
  have h2 : ρ * s ≤ σ * s := mul_le_mul_of_nonneg_right hρσ hs0.le
  have h3 := hY' (by linarith [mul_nonneg hρ.le (by linarith : 0 ≤ -c)]) (mul_pos hρ hs0)
    (by linarith)
  linarith [mul_pos hρ hs0]

/-- **The loop around the left hole on its way to the circle.**  Let `(-2 + ρ c, ρ s)` be a point
of the image of the second lift, `τ` the distance to the circle of the curve `Φ₄` in its direction,
and `σ` a radius between `ρ` and `τ`.  The point `(-2 + σ c, σ s)` is not a point of the circle of
radius `7 / 4` about `(2, 0)` at the height `4 / 5`. -/
theorem ne_of_left_segment {ρ τ c s σ u : ℝ} (hcs : s ^ 2 + c ^ 2 = 1) (hρ : 0 < ρ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hσ : σ = (1 - u) * ρ + u * τ) (hτ : 1 < τ) (hτ3 : τ < 3)
    (hτ2 : τ ^ 2 - τ * c + 1 / 4 = (39 / 16) ^ 2) (hX : -2 + ρ * c < 2)
    (hX' : -2 ≤ -2 + ρ * c → 0 < ρ * s → ρ * s ≤ 4 / 5 →
      -(-2 + ρ * c) + 3 / 4 * (ρ * s) < 1 / 8)
    (hD : (-2 + σ * c - 2) ^ 2 + (σ * s) ^ 2 = (7 / 4) ^ 2) : σ * s ≠ 4 / 5 := by
  intro hs
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hσ0 : 0 < σ := by
    rw [hσ]
    exact convex_Ioi (0 : ℝ) hρ (by linarith : 0 < τ) hu1 hu.1 (sub_add_cancel 1 u)
  have hc1 : c ≤ 1 := by linarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hs0 : 0 < s := by
    by_contra hcon
    linarith [mul_nonneg hσ0.le (by linarith : 0 ≤ -s)]
  have hσc : σ * c = (1 - u) * (ρ * c) + u * (τ * c) := by
    rw [hσ]
    ring
  have hσ4 : σ * c ≤ 4 := by
    have h1 : τ * c ≤ 4 := by nlinarith
    rw [hσc]
    linarith [mul_nonneg hu1 (by linarith : 0 ≤ 4 - ρ * c), mul_nonneg hu.1 (sub_nonneg.2 h1)]
  rw [hs] at hD
  -- the first coordinate of the point is close to `4 / 9`
  have hx1 : σ * c < 245 / 100 := by nlinarith
  have hx2 : 244 / 100 < σ * c := by nlinarith
  have hc0 : 0 < c := by
    by_contra hcon
    linarith [mul_nonneg hσ0.le (by linarith : 0 ≤ -c)]
  have hsq : (σ * c) ^ 2 + (σ * s) ^ 2 = σ ^ 2 := by linear_combination σ ^ 2 * hcs
  rw [hs] at hsq
  have hστ : σ < τ := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := mul_nonneg (sub_nonneg.2 hcon) (by linarith : 0 ≤ σ + τ - c)
    nlinarith
  have hρσ : ρ ≤ σ := by
    by_contra hcon
    rw [not_le] at hcon
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rw [← hu0] at hσ
      linarith
    · linarith [mul_nonneg hu1 (sub_nonneg.2 hcon.le), mul_pos hu0 (sub_pos.2 hστ)]
  have hcs' : 0 ≤ c - 3 / 4 * s := by
    by_contra hcon
    linarith [mul_nonneg hσ0.le (by linarith : 0 ≤ -(c - 3 / 4 * s))]
  have h1 := mul_le_mul_of_nonneg_right hρσ hcs'
  have h2 := mul_le_mul_of_nonneg_right hρσ hs0.le
  linarith [hX' (by linarith [mul_pos hρ hc0]) (mul_pos hρ hs0) (by linarith)]

/-- **The crossings of the two circles.**  The circle of the curve `Φ₄`, in polar form about the
centre `(-2, 0)`, and the circle of radius `7 / 4` about `(2, 0)` meet at distance more than `1`
from the horizontal axis. -/
theorem one_lt_abs_of_circles {θ ϑ : ℝ}
    (hx : 2 + 7 / 4 * cos ϑ = -2 + leftRadius θ * cos θ)
    (hy : 7 / 4 * sin ϑ = leftRadius θ * sin θ) : 1 < |leftRadius θ * sin θ| := by
  have h := leftRadius_sq θ
  have hcs := sin_sq_add_cos_sq θ
  have hcs' := sin_sq_add_cos_sq ϑ
  have hsq : (leftRadius θ * cos θ) ^ 2 + (leftRadius θ * sin θ) ^ 2 = leftRadius θ ^ 2 := by
    linear_combination leftRadius θ ^ 2 * hcs
  have hD : (leftRadius θ * cos θ - 4) ^ 2 + (leftRadius θ * sin θ) ^ 2 = (7 / 4) ^ 2 := by
    rw [← hy, show leftRadius θ * cos θ - 4 = 7 / 4 * cos ϑ by linarith]
    linear_combination (7 / 4) ^ 2 * hcs'
  have hxx : leftRadius θ * cos θ = 4769 / 1792 := by linarith
  rw [hxx] at hD
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs]
  linarith

end Skein.TwicePuncturedDisc
