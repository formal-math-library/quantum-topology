/-
The points of the small loop and of the big loop of the kinked curve, piece by piece.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkNest

/-!
# The pieces of the kinked curve

The image under the plane map of the plumbing of the curve of slope `(1, 2)` of the punctured
torus is made of two crossings of the band and two vertical lines of the strip.  The node cuts it
into a small loop and a big loop.  This file names the property of the points of the plane that
the points of the small loop have, `Skein.TwicePuncturedDisc.Plumbing.Inner`, and the property
that the points of the big loop have, `Skein.TwicePuncturedDisc.Plumbing.Outer`; it derives from
them the comparison of the two loops along the rays from `X₀ = (0, 1/4)` and the position of
these rays with respect to the holes, and it proves that the points of each piece of the curve
have the property of their loop.

## Main definitions

* `Skein.TwicePuncturedDisc.Plumbing.Inner`: a point of the fold with `|μ| < 2/5` in the cone
  `9/10 |x| ≤ y`.
* `Skein.TwicePuncturedDisc.Plumbing.Outer`: a point of the fold with `|μ| ≥ 2/5` or below the
  axis, separated from `X₀` and each of the two holes by a line.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.Inner.one_lt_of_outer`: an outer point on the ray from `X₀`
  through an inner point above the axis is farther from `X₀`.
* `Skein.TwicePuncturedDisc.Plumbing.Inner.one_lt`,
  `Skein.TwicePuncturedDisc.Plumbing.Outer.one_lt`: the segment from `X₀` to an inner point and
  the part of the ray from `X₀` beyond an outer point miss the holes.
* `Skein.TwicePuncturedDisc.Plumbing.inner_of_forward`, `outer_of_forward`, `inner_of_backward`,
  `outer_of_backward`, `inner_of_vertical`, `outer_of_vertical`: the six pieces, in the
  coordinates `(μ, ϑ)` of the fold.
-/

open Real

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The property of the points of the small loop of the kinked curve: the point `(x, y)` is the
image under the fold of a point `(μ, ϑ)` of the cylinder with `|μ| < 2/5`, and lies in the cone
`9/10 |x| ≤ y`. -/
def Inner (x y : ℝ) : Prop :=
  ∃ μ ϑ, x = foldX μ ϑ ∧ y = foldY μ ϑ ∧ |μ| < 2 / 5 ∧ 9 / 10 * |x| ≤ y

/-- The property of the points of the big loop of the kinked curve: the point `(x, y)` is the
image under the fold of a point `(μ, ϑ)` of the cylinder with `|μ| ≥ 2/5`, or lies on or below
the axis; and for each of the two holes, one of five lines separates it from `X₀ = (0, 1/4)` and
the hole. -/
def Outer (x y : ℝ) : Prop :=
  ∃ μ ϑ, x = foldX μ ϑ ∧ y = foldY μ ϑ ∧ (2 / 5 ≤ |μ| ∨ y ≤ 0) ∧
    (x < 0 ∨ 3 * x + 4 * y < 1 ∨ y < -1 ∨ 1 < y ∨ 3 < x) ∧
    (0 < x ∨ -(3 * x) + 4 * y < 1 ∨ y < -1 ∨ 1 < y ∨ x < -3)

/-! ### Consequences -/

/-- The segment from `X₀ = (0, 1/4)` to an inner point stays at distance greater than `1` from
the centres of the two holes. -/
theorem Inner.one_lt {x y : ℝ} (h : Inner x y) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    1 < (l * x - 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 ∧
      1 < (l * x + 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 := by
  obtain ⟨μ, ϑ, -, -, -, hc⟩ := h
  exact one_lt_of_cone hc h0 h1

/-- The part beyond an outer point of the ray from `X₀ = (0, 1/4)` through it stays at distance
greater than `1` from the centres of the two holes. -/
theorem Outer.one_lt {x y : ℝ} (h : Outer x y) {l : ℝ} (hl : 1 ≤ l) :
    1 < (l * x - 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 ∧
      1 < (l * x + 2) ^ 2 + (1 / 4 + l * (y - 1 / 4)) ^ 2 := by
  obtain ⟨μ, ϑ, -, -, -, hr, hl'⟩ := h
  exact ⟨one_lt_of_sep_right hl hr, one_lt_of_sep_left hl hl'⟩

/-- **The small loop lies inside the big loop.**  If an outer point lies on the ray from
`X₀ = (0, 1/4)` through an inner point above the axis, it is farther from `X₀`. -/
theorem Inner.one_lt_of_outer {x y x' y' ρ : ℝ} (h : Inner x y) (hy : 0 < y) (h' : Outer x' y')
    (hρ : 0 < ρ) (hX : x' = ρ * x) (hY : y' - 1 / 4 = ρ * (y - 1 / 4)) : 1 < ρ := by
  obtain ⟨μ, ϑ, rfl, rfl, hμ, -⟩ := h
  obtain ⟨μ', ϑ', rfl, rfl, hQ, -, -⟩ := h'
  obtain ⟨h1, h2⟩ := one_le_of_fold_eq_smul hμ hy.le hQ hρ hX hY
  rcases h1.lt_or_eq with h3 | h3
  · exact h3
  · exact absurd (h2 h3.symm) hy.ne'

/-- The mirror image of an inner point in the vertical axis is an inner point. -/
theorem Inner.neg {x y : ℝ} (h : Inner x y) : Inner (-x) y := by
  obtain ⟨μ, ϑ, rfl, rfl, hμ, hc⟩ := h
  refine ⟨-μ, ϑ + π, (foldX_add_pi_neg μ ϑ).symm, (foldY_add_pi_neg μ ϑ).symm, ?_, ?_⟩
  · rwa [abs_neg]
  · rwa [abs_neg]

/-- The mirror image of an outer point in the vertical axis is an outer point. -/
theorem Outer.neg {x y : ℝ} (h : Outer x y) : Outer (-x) y := by
  obtain ⟨μ, ϑ, rfl, rfl, hQ, hr, hl⟩ := h
  refine ⟨-μ, ϑ + π, (foldX_add_pi_neg μ ϑ).symm, (foldY_add_pi_neg μ ϑ).symm, ?_, ?_, ?_⟩
  · rwa [abs_neg]
  · rcases hl with h | h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  · rcases hr with h | h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

/-! ### Inner and outer points in the coordinates of the fold -/

/-- A point of the fold with `|sin ϑ| ≤ μ < 2/5` and `cos ϑ ≥ 9/10` is an inner point. -/
theorem inner_of_le {μ ϑ : ℝ} (h1 : |sin ϑ| ≤ μ) (h2 : μ < 2 / 5) (h3 : 9 / 10 ≤ cos ϑ) :
    Inner (foldX μ ϑ) (foldY μ ϑ) := by
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans h1
  refine ⟨μ, ϑ, rfl, rfl, by rw [abs_of_nonneg hμ0]; exact h2, ?_⟩
  have hb := sin_sq_add_cos_sq ϑ
  refine cone_of_arch (sb := |sin ϑ|) (cb := cos ϑ) (by rw [sq_abs]; exact hb) (abs_nonneg _) h3
    h1 le_rfl (by linarith)

/-- A point of the figure-eight curve on or below the axis, or with `|sin ϑ| ≥ 2/5`, is an outer
point. -/
theorem outer_of_core {ϑ : ℝ} (h : sin ϑ * cos ϑ ≤ 0 ∨ 2 / 5 ≤ |sin ϑ|) :
    Outer (foldX (sin ϑ) ϑ) (foldY (sin ϑ) ϑ) := by
  refine ⟨sin ϑ, ϑ, rfl, rfl, ?_, ?_, ?_⟩
  · rcases h with h | h
    · right
      rw [foldY_sin]
      nlinarith
    · exact Or.inl h
  · rw [foldX_sin, foldY_sin]
    exact sep_right_of_core (sin_sq_add_cos_sq ϑ) h
  · rw [foldX_sin, foldY_sin]
    exact sep_left_of_core (sin_sq_add_cos_sq ϑ) h

/-- A point of an arch of the fold, with `|sin ϑ| ≤ sin ϑb ≤ μ` and `cos ϑ > 0`, is an outer point
as soon as `sin ϑb ≥ 2/5` and `sin ϑb cos ϑb > 3/10`. -/
theorem outer_of_arch {μ ϑ sb cb : ℝ} (hb : sb ^ 2 + cb ^ 2 = 1) (hcb : 0 ≤ cb) (hsb : 2 / 5 ≤ sb)
    (hp : 3 / 10 < sb * cb) (h1 : |sin ϑ| ≤ sb) (h2 : sb ≤ μ) (h3 : 0 < cos ϑ) :
    Outer (foldX μ ϑ) (foldY μ ϑ) := by
  have hy := one_lt_foldY_of_arch hb (by linarith) hcb hp h2 h1 h3
  refine ⟨μ, ϑ, rfl, rfl, Or.inl ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))

/-! ### Estimates of sines and cosines -/

/-- For `0 ≤ a ≤ 7/20`, `sin a + 1/40 < 2/5`. -/
theorem sin_add_lt_of_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 7 / 20) : sin a + 1 / 40 < 2 / 5 := by
  have h := sin_le h0
  linarith

/-- For `|a| ≤ 7/20`, `cos a ≥ 9/10`. -/
theorem le_cos_of_abs_le {a : ℝ} (h : |a| ≤ 7 / 20) : 9 / 10 ≤ cos a := by
  have h1 := one_sub_sq_div_two_le_cos (x := a)
  have h2 : a ^ 2 ≤ (7 / 20) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  linarith

/-- For `9/20 ≤ a ≤ 8/15`: `sin a ≥ 2/5`, `sin a cos a > 3/10` and `cos a > 0`. -/
theorem sin_cos_of_mem {a : ℝ} (h0 : 9 / 20 ≤ a) (h1 : a ≤ 8 / 15) :
    2 / 5 ≤ sin a ∧ 3 / 10 < sin a * cos a ∧ 0 < cos a := by
  have hs := sin_gt_sub_cube (x := a) (by linarith)
  have hc := one_sub_sq_div_two_le_cos (x := a)
  have h2 : 427 / 1000 ≤ a - a ^ 3 / 6 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), sq_nonneg a,
      mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ a)]
  have h3 : 857 / 1000 ≤ 1 - a ^ 2 / 2 := by nlinarith
  have h4 : 427 / 1000 ≤ sin a := by linarith
  have h5 : 857 / 1000 ≤ cos a := by linarith
  refine ⟨by linarith, ?_, by linarith⟩
  nlinarith [mul_le_mul h4 h5 (by norm_num) (by linarith)]

/-- For `9/20 ≤ ϑ ≤ π`, either `sin ϑ cos ϑ ≤ 0` or `sin ϑ ≥ 2/5`. -/
theorem sin_mul_cos_nonpos_or {ϑ : ℝ} (h0 : 9 / 20 ≤ ϑ) (h1 : ϑ ≤ π) :
    sin ϑ * cos ϑ ≤ 0 ∨ 2 / 5 ≤ sin ϑ := by
  have hπ := pi_gt_three
  rcases le_or_gt ϑ (π / 2) with h | h
  · right
    have h2 := (sin_cos_of_mem (a := 9 / 20) le_rfl (by norm_num)).1
    have h3 : sin (9 / 20) ≤ sin ϑ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h0
    linarith
  · left
    exact mul_nonpos_of_nonneg_of_nonpos (sin_nonneg_of_nonneg_of_le_pi (by linarith) h1)
      (cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith))

/-- For `|ϑ| ≤ a ≤ π/2`, `|sin ϑ| ≤ sin a`. -/
theorem abs_sin_le_of_abs_le {ϑ a : ℝ} (h : |ϑ| ≤ a) (ha : a ≤ π / 2) : |sin ϑ| ≤ sin a := by
  have hπ := pi_pos
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ϑ]) ha h

/-! ### The pieces of the kinked curve -/

/-- Just after the node, above the core: a point of the fold with `0 ≤ ϑ ≤ 7/20` and
`sin ϑ ≤ μ ≤ sin ϑ + 1/40` is an inner point. -/
theorem inner_of_node {ϑ ε : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 7 / 20) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 40) :
    Inner (foldX (sin ϑ + ε) ϑ) (foldY (sin ϑ + ε) ϑ) := by
  have hπ := pi_gt_three
  have hs : 0 ≤ sin ϑ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  refine inner_of_le ?_ ?_ (le_cos_of_abs_le ?_)
  · rw [abs_of_nonneg hs]
    linarith
  · have := sin_add_lt_of_le h0 h1
    linarith
  · rwa [abs_of_nonneg h0]

/-- Far from the node, on or above the core: a point of the fold with `9/20 ≤ ϑ ≤ π` and
`sin ϑ ≤ μ`, on the core unless `ϑ ≤ 8/15`, is an outer point. -/
theorem outer_of_node {ϑ ε : ℝ} (h0 : 9 / 20 ≤ ϑ) (h1 : ϑ ≤ π) (hε : 0 ≤ ε)
    (h : ε = 0 ∨ ϑ ≤ 8 / 15) : Outer (foldX (sin ϑ + ε) ϑ) (foldY (sin ϑ + ε) ϑ) := by
  rcases h with rfl | h
  · rw [add_zero]
    refine outer_of_core ?_
    rcases sin_mul_cos_nonpos_or h0 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (h2.trans (le_abs_self _))
  · obtain ⟨h2, h3, h4⟩ := sin_cos_of_mem h0 h
    refine outer_of_arch (sin_sq_add_cos_sq ϑ) h4.le h2 h3 ?_ (by linarith) h4
    rw [abs_of_nonneg (by linarith)]

/-- The first crossing of the band, after the node: the angle is in `[2π, 2π + 7/20]` and the
point is on or above the core. -/
theorem inner_of_forward {θ ε : ℝ} (h0 : 2 * π ≤ θ) (h1 : θ ≤ 2 * π + 7 / 20) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 40) : Inner (foldX (sin θ + ε) θ) (foldY (sin θ + ε) θ) := by
  have h := inner_of_node (ϑ := θ - 2 * π) (by linarith) (by linarith) hε hε'
  rwa [sin_sub_two_pi, ← foldX_add_two_pi, ← foldY_add_two_pi, sub_add_cancel] at h

/-- The first crossing of the band, before the node: the angle is in `[π + 9/20, 2π]` and the
point is on or below the core, on the core unless the angle is at most `π + 8/15`. -/
theorem outer_of_forward {θ ε : ℝ} (h0 : π + 9 / 20 ≤ θ) (h1 : θ ≤ 2 * π) (hε : ε ≤ 0)
    (h : ε = 0 ∨ θ ≤ π + 8 / 15) : Outer (foldX (sin θ + ε) θ) (foldY (sin θ + ε) θ) := by
  have h2 := (outer_of_node (ϑ := θ - π) (ε := -ε) (by linarith) (by linarith) (by linarith)
    (h.imp (fun h => by rw [h, neg_zero]) fun h => by linarith)).neg
  rwa [← foldX_add_pi_neg, ← foldY_add_pi_neg, sin_sub_pi, sub_add_cancel, ← neg_add,
    neg_neg] at h2

/-- The second crossing of the band, before the node: the angle is in `[3π, 3π + 7/20]` and the
point is on or below the core. -/
theorem inner_of_backward {θ ε : ℝ} (h0 : 3 * π ≤ θ) (h1 : θ ≤ 3 * π + 7 / 20) (hε : ε ≤ 0)
    (hε' : -(1 / 40) ≤ ε) : Inner (foldX (sin θ + ε) θ) (foldY (sin θ + ε) θ) := by
  have h2 := (inner_of_forward (θ := θ - π) (ε := -ε) (by linarith) (by linarith) (by linarith)
    (by linarith)).neg
  rwa [← foldX_add_pi_neg, ← foldY_add_pi_neg, sin_sub_pi, sub_add_cancel, ← neg_add,
    neg_neg] at h2

/-- The second crossing of the band, after the node: the angle is in `[2π + 9/20, 3π]` and the
point is on or above the core, on the core unless the angle is at most `2π + 8/15`. -/
theorem outer_of_backward {θ ε : ℝ} (h0 : 2 * π + 9 / 20 ≤ θ) (h1 : θ ≤ 3 * π) (hε : 0 ≤ ε)
    (h : ε = 0 ∨ θ ≤ 2 * π + 8 / 15) : Outer (foldX (sin θ + ε) θ) (foldY (sin θ + ε) θ) := by
  have h2 := outer_of_node (ϑ := θ - 2 * π) (by linarith) (by linarith) hε
    (h.imp id fun h => by linarith)
  rwa [sin_sub_two_pi, ← foldX_add_two_pi, ← foldY_add_two_pi, sub_add_cancel] at h2

/-- The inner vertical line of the strip: base angle `0 ≤ a ≤ 7/20`. -/
theorem inner_of_vertical {a τ c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 7 / 20) (hτ : |τ| ≤ 1) (hc : 0 ≤ c)
    (hc' : c ≤ 1) :
    Inner (foldX (sin a + 1 / 40 * c) (-(a * τ))) (foldY (sin a + 1 / 40 * c) (-(a * τ))) := by
  have hπ := pi_gt_three
  have h2 : |-(a * τ)| ≤ a := by
    rw [abs_neg, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 hτ
  refine inner_of_le ?_ ?_ (le_cos_of_abs_le (h2.trans h1))
  · have := abs_sin_le_of_abs_le h2 (by linarith)
    linarith
  · have := sin_add_lt_of_le h0 h1
    linarith

/-- The outer vertical line of the strip: base angle `9/20 ≤ a ≤ 8/15`. -/
theorem outer_of_vertical {a τ c : ℝ} (h0 : 9 / 20 ≤ a) (h1 : a ≤ 8 / 15) (hτ : |τ| ≤ 1)
    (hc : 0 ≤ c) :
    Outer (foldX (sin a + 1 / 40 * c) (-(a * τ))) (foldY (sin a + 1 / 40 * c) (-(a * τ))) := by
  have hπ := pi_gt_three
  have h2 : |-(a * τ)| ≤ a := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hτ
  obtain ⟨h3, h4, h5⟩ := sin_cos_of_mem h0 h1
  refine outer_of_arch (sin_sq_add_cos_sq a) h5.le h3 h4 (abs_sin_le_of_abs_le h2 (by linarith))
    (by linarith) ?_
  exact cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩

end Skein.TwicePuncturedDisc.Plumbing
