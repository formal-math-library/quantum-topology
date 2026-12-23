/-
The notched loops of the twice-punctured disc: closed curves which wind twice about a point of
the axis between the two holes.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.RadialFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The notched loops

For a point `(0, y)` of the axis between the two holes of the twice-punctured disc, with
`-24 / 25 ≤ y ≤ 1 / 4`, the *notched loop* about `(0, y)` is the closed curve
`(0, y) + R (sin 2α, -cos 2α)` with the radius
`R = 1 / 2 + (3 + y cos 2α) ψ (sin α)`, where `ψ` is a smooth function which vanishes at `0`, is
`1` on `[3 / 10, ∞)`, lies in `(0, 1]` on the positive reals and in `[-1 / 10, 0)` on the negative
reals.  The curve winds twice about `(0, y)`:

* for `sin α ≥ 3 / 10` its point is at distance at least `7 / 2` from the centre of the disc, and
  the ray from `(0, y)` beyond it only gets further from the centre;
* for `0 ≤ sin α ≤ 3 / 10` its direction from `(0, y)` is steep downwards, and the whole ray from
  `(0, y)` in this direction misses the two holes: this is the notch by which the big loop
  reaches the double point, straight below `(0, y)` at distance `1 / 2`;
* for `sin α < 0` the radius is less than `1 / 2`: the small loop stays between the holes.

The radius is an affine function of `y`, so the straight-line homotopy between the notched loops
about two points of the axis, along equal directions, consists of notched loops.

## Main definitions and results

* `Skein.TwicePuncturedDisc.notchProfile`, `Skein.TwicePuncturedDisc.notchRadius`: the function
  `ψ` and the radius `R`.
* `Skein.TwicePuncturedDisc.notchRadius_lt_of_antipodal`: the small loop is inside the big loop.
* `Skein.TwicePuncturedDisc.notch_one_lt`: the ray beyond a point of the big loop misses the
  holes.
* `Skein.TwicePuncturedDisc.notch_mem_interior`: the notched loop lies in the interior of the
  twice-punctured disc.
-/

open Real Set TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The profile of the notched loops: a smooth function which vanishes at `0`, is `1` on
`[3 / 10, ∞)`, lies in `(0, 1]` on the positive reals and in `[-1 / 10, 0)` on the negative
reals. -/
def notchProfile (s : ℝ) : ℝ :=
  Real.smoothTransition (10 / 3 * s) - 1 / 10 * Real.smoothTransition (-(10 / 3 * s))

/-- The profile of the notched loops is smooth. -/
theorem contDiff_notchProfile : ContDiff ℝ ∞ notchProfile :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).sub
    (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id).neg))

/-- On the nonnegative reals the profile is the smooth transition function of `10 s / 3`. -/
theorem notchProfile_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    notchProfile s = Real.smoothTransition (10 / 3 * s) := by
  have h : Real.smoothTransition (-(10 / 3 * s)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold notchProfile
  rw [h, mul_zero, sub_zero]

/-- On the nonpositive reals the profile is `-1 / 10` times the smooth transition function of
`-10 s / 3`. -/
theorem notchProfile_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    notchProfile s = -(1 / 10 * Real.smoothTransition (-(10 / 3 * s))) := by
  have h : Real.smoothTransition (10 / 3 * s) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold notchProfile
  rw [h, zero_sub]

/-- The profile is at least `-1 / 10`. -/
theorem neg_le_notchProfile (s : ℝ) : -(1 / 10) ≤ notchProfile s := by
  rcases le_total 0 s with hs | hs
  · rw [notchProfile_of_nonneg hs]
    linarith [Real.smoothTransition.nonneg (10 / 3 * s)]
  · rw [notchProfile_of_nonpos hs]
    linarith [Real.smoothTransition.le_one (-(10 / 3 * s))]

/-- The profile is at most `1`. -/
theorem notchProfile_le_one (s : ℝ) : notchProfile s ≤ 1 := by
  rcases le_total 0 s with hs | hs
  · rw [notchProfile_of_nonneg hs]
    exact Real.smoothTransition.le_one _
  · rw [notchProfile_of_nonpos hs]
    linarith [Real.smoothTransition.nonneg (-(10 / 3 * s))]

/-- The profile is positive on the positive reals. -/
theorem notchProfile_pos {s : ℝ} (hs : 0 < s) : 0 < notchProfile s := by
  rw [notchProfile_of_nonneg hs.le]
  exact Real.smoothTransition.pos_of_pos (by positivity)

/-- The profile is negative on the negative reals. -/
theorem notchProfile_neg {s : ℝ} (hs : s < 0) : notchProfile s < 0 := by
  rw [notchProfile_of_nonpos hs.le]
  have := Real.smoothTransition.pos_of_pos (show 0 < -(10 / 3 * s) by linarith)
  linarith

/-- The profile vanishes at `0`. -/
theorem notchProfile_zero : notchProfile 0 = 0 := by
  rw [notchProfile_of_nonneg le_rfl, mul_zero, Real.smoothTransition.zero]

/-- The profile is `1` on `[3 / 10, ∞)`. -/
theorem notchProfile_of_le {s : ℝ} (hs : 3 / 10 ≤ s) : notchProfile s = 1 := by
  rw [notchProfile_of_nonneg (by linarith)]
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The radius of the notched loop about the point `(0, y)`, in the direction
`(sin 2α, -cos 2α)`. -/
def notchRadius (y α : ℝ) : ℝ := 1 / 2 + (3 + y * cos (2 * α)) * notchProfile (sin α)

/-- The radius of the notched loops is an affine function of `y`. -/
theorem notchRadius_affine (u y₀ y₁ α : ℝ) :
    notchRadius ((1 - u) * y₀ + u * y₁) α = (1 - u) * notchRadius y₀ α + u * notchRadius y₁ α := by
  unfold notchRadius
  ring

/-- The radius of the notched loop along a smooth half-angle is smooth. -/
theorem contDiff_notchRadius (y : ℝ) {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ fun t => notchRadius y (α t) :=
  contDiff_const.add ((contDiff_const.add (contDiff_const.mul
    (contDiff_cos.comp (contDiff_const.mul hα)))).mul
      (contDiff_notchProfile.comp (contDiff_sin.comp hα)))

/-- The radius of the notched loop only depends on the half-angle modulo `2π`. -/
theorem notchRadius_add_two_pi (y α : ℝ) : notchRadius y (α + 2 * π) = notchRadius y α := by
  have e : 2 * (α + 2 * π) = 2 * α + 2 * π + 2 * π := by ring
  simp only [notchRadius, e, cos_add_two_pi, sin_add_two_pi]

/-- For `|y| ≤ 1` the product `y cos θ` lies between `-1` and `1`. -/
theorem abs_mul_cos_le_one {y : ℝ} (hy : |y| ≤ 1) (θ : ℝ) : |y * cos θ| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hy (abs_nonneg _) (abs_cos_le_one θ)

/-- The coefficient `3 + y cos 2α` lies between `2` and `4`. -/
theorem notchCoeff_mem {y : ℝ} (hy : |y| ≤ 1) (α : ℝ) :
    2 ≤ 3 + y * cos (2 * α) ∧ 3 + y * cos (2 * α) ≤ 4 := by
  have h := abs_le.1 (abs_mul_cos_le_one hy (2 * α))
  constructor <;> linarith [h.1, h.2]

/-- The radius of the notched loops is at least `1 / 10`. -/
theorem notchRadius_pos {y : ℝ} (hy : |y| ≤ 1) (α : ℝ) : 0 < notchRadius y α := by
  obtain ⟨h2, h4⟩ := notchCoeff_mem hy α
  have h := neg_le_notchProfile (sin α)
  unfold notchRadius
  nlinarith

/-- The radius of the notched loop is at most `7 / 2 + y cos 2α`. -/
theorem notchRadius_le {y : ℝ} (hy : |y| ≤ 1) (α : ℝ) :
    notchRadius y α ≤ 7 / 2 + y * cos (2 * α) := by
  obtain ⟨h2, h4⟩ := notchCoeff_mem hy α
  have h := notchProfile_le_one (sin α)
  unfold notchRadius
  nlinarith

/-- On the small loop, `sin α ≤ 0`, the radius of the notched loop is at most `1 / 2`. -/
theorem notchRadius_le_half {y α : ℝ} (hy : |y| ≤ 1) (hs : sin α ≤ 0) :
    notchRadius y α ≤ 1 / 2 := by
  obtain ⟨h2, h4⟩ := notchCoeff_mem hy α
  have h : notchProfile (sin α) ≤ 0 := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [h0, notchProfile_zero]
    · exact (notchProfile_neg h0).le
  unfold notchRadius
  nlinarith

/-- **The small loop of a notched loop is inside its big loop.**  If `sin α > 0` and
`(cos α', sin α')` is opposite to `(cos α, sin α)`, the radius at `α'` is smaller than the radius
at `α`. -/
theorem notchRadius_lt_of_antipodal {y α α' : ℝ} (hy : |y| ≤ 1) (hpos : 0 < sin α)
    (hs : sin α' = -sin α) (hc : cos α' = -cos α) : notchRadius y α' < notchRadius y α := by
  obtain ⟨h2, h4⟩ := notchCoeff_mem hy α
  have e : cos (2 * α') = cos (2 * α) := by
    rw [cos_two_mul, cos_two_mul, hc]
    ring
  have h1 := notchProfile_pos hpos
  have h3 : notchProfile (sin α') < 0 := notchProfile_neg (by linarith)
  unfold notchRadius
  rw [e]
  nlinarith

/-- **Rays beyond the big loop of a notched loop.**  For `-1 ≤ y ≤ 1 / 4` and `sin α ≥ 0`, the
points of the ray from `(0, y)` in the direction `(sin 2α, -cos 2α)` at distance at least the
radius of the notched loop are at distance more than `1` from the centres of the two holes. -/
theorem notch_one_lt {y α ρ : ℝ} (hy : -1 ≤ y) (hy' : y ≤ 1 / 4) (hs : 0 ≤ sin α)
    (hρ : notchRadius y α ≤ ρ) :
    1 < (ρ * sin (2 * α) - 2) ^ 2 + (y - ρ * cos (2 * α)) ^ 2 ∧
      1 < (ρ * sin (2 * α) + 2) ^ 2 + (y - ρ * cos (2 * α)) ^ 2 := by
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy, by linarith⟩
  have hR := notchRadius_pos hy1 α
  have h2 := sin_sq_add_cos_sq (2 * α)
  rcases le_total (3 / 10) (sin α) with h3 | h3
  · -- far from the centre of the disc
    have hR' : notchRadius y α = 7 / 2 + y * cos (2 * α) := by
      unfold notchRadius
      rw [notchProfile_of_le h3]
      ring
    refine one_lt_of_nine_lt ?_
    have e : (ρ * sin (2 * α)) ^ 2 + (y - ρ * cos (2 * α)) ^ 2 =
        49 / 4 + y ^ 2 * sin (2 * α) ^ 2 +
          (ρ - notchRadius y α) * (ρ - notchRadius y α + 7) := by
      rw [hR']
      linear_combination (ρ ^ 2 - y ^ 2) * h2
    have h4 : 0 ≤ (ρ - notchRadius y α) * (ρ - notchRadius y α + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (y * sin (2 * α))]
  · -- steep downwards
    have h1 := sin_sq_add_cos_sq α
    have hc2 : 41 / 50 ≤ cos (2 * α) := by
      rw [cos_two_mul']
      nlinarith
    have hs2 : |sin (2 * α)| ≤ 3 / 5 := by
      rw [sin_two_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hs]
      have := abs_cos_le_one α
      nlinarith [abs_nonneg (cos α)]
    rcases lt_or_ge ρ (5 / 3) with h5 | h5
    · refine one_lt_of_abs_lt_one _ ?_
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (sin (2 * α))]
    · refine one_lt_of_one_lt_sq _ ?_
      have : y - ρ * cos (2 * α) < -1 := by nlinarith
      nlinarith

/-- The point of the notched loop about `(0, y)` is at distance less than `4` from the centre of
the disc. -/
theorem notch_sq_lt {y : ℝ} (hy : |y| ≤ 1) (α : ℝ) :
    (notchRadius y α * sin (2 * α)) ^ 2 + (y - notchRadius y α * cos (2 * α)) ^ 2 < 16 := by
  have hR := notchRadius_pos hy α
  have hR' := notchRadius_le hy α
  have h2 := sin_sq_add_cos_sq (2 * α)
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have ht := abs_le.1 (abs_mul_cos_le_one hy (2 * α))
  have e : (notchRadius y α * sin (2 * α)) ^ 2 + (y - notchRadius y α * cos (2 * α)) ^ 2 =
      (notchRadius y α - y * cos (2 * α)) ^ 2 + y ^ 2 * sin (2 * α) ^ 2 := by
    linear_combination (notchRadius y α ^ 2 - y ^ 2) * h2
  have h3 : (notchRadius y α - y * cos (2 * α)) ^ 2 ≤ 49 / 4 := by
    have h5 : |notchRadius y α - y * cos (2 * α)| ≤ 7 / 2 :=
      abs_le.2 ⟨by linarith [ht.2], by linarith⟩
    rw [← sq_abs]
    nlinarith [abs_nonneg (notchRadius y α - y * cos (2 * α))]
  have h4 : y ^ 2 * sin (2 * α) ^ 2 ≤ 1 := by
    have : y ^ 2 ≤ 1 := by nlinarith
    have : sin (2 * α) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos (2 * α))]
    nlinarith [sq_nonneg y, sq_nonneg (sin (2 * α))]
  linarith

/-- **The notched loops lie in the twice-punctured disc.**  For `-1 ≤ y ≤ 1 / 4` the point of
the notched loop about `(0, y)` lies in the interior of the twice-punctured disc. -/
theorem notch_mem_interior {y : ℝ} (hy : -1 ≤ y) (hy' : y ≤ 1 / 4) (α : ℝ) :
    (!₂[notchRadius y α * sin (2 * α), y - notchRadius y α * cos (2 * α)] :
      EuclideanSpace ℝ (Fin 2)) ∈ Opens.interior twicePuncturedDisc := by
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy, by linarith⟩
  have hR := notchRadius_pos hy1 α
  have h : 1 < (notchRadius y α * sin (2 * α) - 2) ^ 2 + (y - notchRadius y α * cos (2 * α)) ^ 2 ∧
      1 < (notchRadius y α * sin (2 * α) + 2) ^ 2 + (y - notchRadius y α * cos (2 * α)) ^ 2 := by
    rcases le_total 0 (sin α) with hs | hs
    · exact notch_one_lt hy hy' hs le_rfl
    · refine one_lt_of_abs_lt_one _ ?_
      rw [abs_mul, abs_of_pos hR]
      have := notchRadius_le_half hy1 hs
      have := abs_sin_le_one (2 * α)
      nlinarith [abs_nonneg (sin (2 * α))]
  exact mk_mem_interior_twicePuncturedDisc (notch_sq_lt hy1 α) h.2 h.1

end Skein.TwicePuncturedDisc
