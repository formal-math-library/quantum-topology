/-
Two families of functions on the circle `ℝ / ℤ`: a family with a birth–death point and a family
with a degenerate critical point of order four.
-/
import Canon.Lemmas.Manifold.CircleTrig

/-!
# Families of functions on the flat circle with degenerate critical points

* `Manifold.FlatTorus.cuspFamily a t`: the function `cos θ (a t sin θ + 1 - 2 (a t)²)` on the
  circle, for a function `a` of the parameter.  Its derivative is
  `-2 π (2 a t sin θ + 1) (sin θ - a t)`, so that for `9 / 10 ≤ a t ≤ 11 / 10` its critical points
  are the points with `sin θ = a t` and those with `2 a t sin θ = -1`.  They are non-degenerate
  with pairwise distinct critical values unless `a t = 1`, when the two critical points with
  `sin θ = a t` have merged into the point `θ = π / 2`, a degenerate critical point with
  non-zero third derivative.
* `Manifold.FlatTorus.quarticFamily t`: the function
  `cos² θ - 2 cos θ + (t - 1 / 2) sin θ (1 + cos θ)`.  At `t = 1 / 2` it is `(1 - cos θ)² - 1`,
  with a critical point at `θ = 0` where its second and third derivatives vanish, and a
  non-degenerate critical point at `θ = π`.  In the coordinate `u = tan (θ / 2)` its derivative
  is `2 (4 u³ - 3 c u² + c) / (1 + u²)²` with `c = t - 1 / 2`, a cubic with one simple real root
  for `0 < |c| ≤ 1 / 2`: at these times the function has two critical points, `θ = π` and the
  root, both non-degenerate and with distinct values.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The family of functions `cos θ (a t sin θ + 1 - 2 (a t)²)` on the circle `ℝ / ℤ`, for a
function `a` of the parameter `t`. -/
def cuspFamily (a : ℝ → ℝ) (t : ℝ) : FlatTorus 1 → ℝ :=
  circleTrig (1 - 2 * a t ^ 2) 0 (a t) 0

/-- The family of functions `cos² θ - 2 cos θ + (t - 1 / 2) sin θ (1 + cos θ)` on the circle
`ℝ / ℤ`. -/
def quarticFamily (t : ℝ) : FlatTorus 1 → ℝ :=
  circleTrig (-2) (t - 1 / 2) (t - 1 / 2) 1

/-! ### Real algebra for the first family -/

/-- The two kinds of zeros of the derivative. -/
theorem cusp_crit_cases {a S : ℝ} (h : (2 * a * S + 1) * (S - a) = 0) : S = a ∨ 2 * a * S = -1 := by
  rcases mul_eq_zero.1 h with h | h
  · right; linarith
  · left; linarith

/-- At a zero of the derivative the second derivative does not vanish, unless `a = 1`. -/
theorem cusp_hess_ne {a S C : ℝ} (ha : 9 / 10 ≤ a) (ha' : a ≠ 1) (hsq : S ^ 2 + C ^ 2 = 1)
    (h : (2 * a * S + 1) * (S - a) = 0) : C * (4 * a * S - 2 * a ^ 2 + 1) ≠ 0 := by
  rcases cusp_crit_cases h with h | h
  · -- S = a
    subst h
    have hlt : S < 1 := by
      rcases lt_or_eq_of_le (show S ≤ 1 by nlinarith [sq_nonneg C]) with h1 | h1
      · exact h1
      · exact absurd h1 ha'
    have hC : C ≠ 0 := by
      intro h0
      rw [h0] at hsq
      nlinarith
    have h2 : (4 * S * S - 2 * S ^ 2 + 1) ≠ 0 := by nlinarith [sq_nonneg S]
    exact mul_ne_zero hC h2
  · have hC : C ≠ 0 := by
      intro h0
      rw [h0] at hsq
      have hS : S ^ 2 = 1 := by linarith
      have h4 : 4 * a ^ 2 * S ^ 2 = 1 := by nlinarith
      nlinarith
    have h2 : (4 * a * S - 2 * a ^ 2 + 1) ≠ 0 := by nlinarith [sq_nonneg a]
    exact mul_ne_zero hC h2

/-- Two zeros of the derivative with the same value of the function have the same sine and
cosine. -/
theorem cusp_value_inj {a S C S' C' : ℝ} (ha : 9 / 10 ≤ a) (ha2 : a ≤ 11 / 10)
    (hsq : S ^ 2 + C ^ 2 = 1) (hsq' : S' ^ 2 + C' ^ 2 = 1)
    (h : (2 * a * S + 1) * (S - a) = 0) (h' : (2 * a * S' + 1) * (S' - a) = 0)
    (hv : C * (a * S + 1 - 2 * a ^ 2) = C' * (a * S' + 1 - 2 * a ^ 2)) : S = S' ∧ C = C' := by
  have key : ∀ {S C S' C' : ℝ}, S ^ 2 + C ^ 2 = 1 → S' ^ 2 + C' ^ 2 = 1 → S = a →
      2 * a * S' = -1 → C * (a * S + 1 - 2 * a ^ 2) = C' * (a * S' + 1 - 2 * a ^ 2) → False := by
    intro S C S' C' hsq hsq' h1 h2 hv
    subst h1
    -- V = C (1 - S^2), V' = C' (1/2 - 2 S^2) with a = S
    have hS1 : S ≤ 1 := by nlinarith [sq_nonneg C]
    have hV : (C * (S * S + 1 - 2 * S ^ 2)) ^ 2 = (1 - S ^ 2) ^ 3 := by
      have : C ^ 2 = 1 - S ^ 2 := by linarith
      calc (C * (S * S + 1 - 2 * S ^ 2)) ^ 2 = C ^ 2 * (1 - S ^ 2) ^ 2 := by ring
        _ = (1 - S ^ 2) ^ 3 := by rw [this]; ring
    have hV' : (C' * (S * S' + 1 - 2 * S ^ 2)) ^ 2 = (1 - S' ^ 2) * (1 / 2 - 2 * S ^ 2) ^ 2 := by
      have h3 : S * S' = -1 / 2 := by linarith
      have : C' ^ 2 = 1 - S' ^ 2 := by linarith
      rw [h3]
      calc (C' * (-1 / 2 + 1 - 2 * S ^ 2)) ^ 2 = C' ^ 2 * (1 / 2 - 2 * S ^ 2) ^ 2 := by ring
        _ = _ := by rw [this]
    have hEq : (1 - S ^ 2) ^ 3 = (1 - S' ^ 2) * (1 / 2 - 2 * S ^ 2) ^ 2 := by
      rw [← hV, ← hV', hv]
    -- bounds
    have hS2 : (81 : ℝ) / 100 ≤ S ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) ha 2
      linarith
    have hS2' : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg C]
    have h4 : 4 * S ^ 2 * S' ^ 2 = 1 := by
      have h5 : (2 * S * S') ^ 2 = 1 := by rw [h2]; norm_num
      linarith [h5, show (2 * S * S') ^ 2 = 4 * S ^ 2 * S' ^ 2 by ring]
    have hS'2 : S' ^ 2 ≤ 31 / 100 := by
      have h5 : 81 / 100 * S' ^ 2 ≤ S ^ 2 * S' ^ 2 :=
        mul_le_mul_of_nonneg_right hS2 (sq_nonneg S')
      linarith
    have hL : (1 - S ^ 2) ^ 3 ≤ 1 / 100 := by
      have h0 : 0 ≤ 1 - S ^ 2 := by linarith
      have h1 : 1 - S ^ 2 ≤ 19 / 100 := by linarith
      have h2 := pow_le_pow_left₀ h0 h1 3
      norm_num at h2
      linarith
    have hR : (8 : ℝ) / 10 ≤ (1 - S' ^ 2) * (1 / 2 - 2 * S ^ 2) ^ 2 := by
      have h0 : (69 : ℝ) / 100 ≤ 1 - S' ^ 2 := by linarith
      have h1 : (112 : ℝ) / 100 ≤ 2 * S ^ 2 - 1 / 2 := by linarith
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 112 / 100) h1 2
      have h3 : (1 / 2 - 2 * S ^ 2) ^ 2 = (2 * S ^ 2 - 1 / 2) ^ 2 := by ring
      rw [h3]
      have h6 := mul_le_mul h0 h2 (by norm_num) (by linarith)
      norm_num at h6
      linarith
    linarith
  rcases cusp_crit_cases h with h1 | h1 <;> rcases cusp_crit_cases h' with h2 | h2
  · -- both S = a
    have hSS : S = S' := by rw [h1, h2]
    refine ⟨hSS, ?_⟩
    subst hSS
    rw [h1] at hv hsq
    by_cases ha1 : a = 1
    · subst ha1
      have hC : C ^ 2 = 0 := by linarith
      have hC' : C' ^ 2 = 0 := by
        have := hsq'
        rw [h1] at this
        linarith
      rw [pow_eq_zero_iff (by norm_num)] at hC hC'
      rw [hC, hC']
    · have h3 : a * a + 1 - 2 * a ^ 2 ≠ 0 := by
        intro h0
        have : a ^ 2 = 1 := by nlinarith
        have : a = 1 := by nlinarith
        exact ha1 this
      exact mul_right_cancel₀ h3 hv
  · exact (key hsq hsq' h1 h2 hv).elim
  · exact (key hsq' hsq h2 h1 hv.symm).elim
  · have ha0 : (2 * a) ≠ 0 := by linarith
    have hSS : S = S' := by
      have : 2 * a * S = 2 * a * S' := by rw [h1, h2]
      exact mul_left_cancel₀ ha0 this
    refine ⟨hSS, ?_⟩
    subst hSS
    have h3 : a * S + 1 - 2 * a ^ 2 ≠ 0 := by
      have : a * S = -1 / 2 := by linarith
      rw [this]
      nlinarith
    exact mul_right_cancel₀ h3 hv

/-! ### Real algebra for the second family -/

/-- The cubic `4 u³ - 3 c u² + c` is positive for `u ≥ 0` when `0 < c ≤ 1 / 2`. -/
theorem quartic_cubic_pos {c u : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hu : 0 ≤ u) :
    0 < 4 * u ^ 3 - 3 * c * u ^ 2 + c := by
  have h1 : 0 < 8 * u ^ 3 - 3 * u ^ 2 + 1 := by
    rcases le_total (3 / 8) u with h | h
    · nlinarith [sq_nonneg u, mul_nonneg hu (sq_nonneg u)]
    · nlinarith [sq_nonneg u]
  have h2 : 4 * u ^ 3 - 3 * c * u ^ 2 + c =
      (1 - 2 * c) * (4 * u ^ 3) + c * (8 * u ^ 3 - 3 * u ^ 2 + 1) := by ring
  rw [h2]
  have h3 : 0 ≤ (1 - 2 * c) * (4 * u ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have h4 : 0 < c * (8 * u ^ 3 - 3 * u ^ 2 + 1) := mul_pos hc0 h1
  linarith

/-- A root of the cubic `4 u³ - 3 c u² + c` has the sign opposite to that of `c`, when
`0 < |c| ≤ 1 / 2`. -/
theorem quartic_cubic_root_sign {c u : ℝ} (hc : |c| ≤ 1 / 2) (h0 : c ≠ 0)
    (hp : 4 * u ^ 3 - 3 * c * u ^ 2 + c = 0) : c * u < 0 := by
  have hc' := abs_le.1 hc
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hu : 0 < u := by
      by_contra hu
      have h := quartic_cubic_pos (c := -c) (u := -u) (by linarith) (by linarith) (by linarith)
      nlinarith
    nlinarith
  · have hu : u < 0 := by
      by_contra hu
      have h := quartic_cubic_pos hpos hc'.2 (not_lt.1 hu)
      linarith
    nlinarith

/-- The cubic `4 u³ - 3 c u² + c` has at most one real root when `0 < |c| ≤ 1 / 2`. -/
theorem quartic_cubic_root_unique {c u u' : ℝ} (hc : |c| ≤ 1 / 2) (h0 : c ≠ 0)
    (hp : 4 * u ^ 3 - 3 * c * u ^ 2 + c = 0) (hp' : 4 * u' ^ 3 - 3 * c * u' ^ 2 + c = 0) :
    u = u' := by
  have hs := quartic_cubic_root_sign hc h0 hp
  have hs' := quartic_cubic_root_sign hc h0 hp'
  have hfac : (u - u') * (4 * (u ^ 2 + u * u' + u' ^ 2) - 3 * c * (u + u')) = 0 := by
    linear_combination hp - hp'
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · exfalso
    nlinarith [sq_nonneg (u + u'), sq_nonneg u, sq_nonneg u', sq_nonneg (u - u')]

/-- A real root of the cubic `4 u³ - 3 c u² + c` is simple when `0 < |c| ≤ 1 / 2`. -/
theorem quartic_cubic_root_simple {c u : ℝ} (hc : |c| ≤ 1 / 2) (h0 : c ≠ 0)
    (hp : 4 * u ^ 3 - 3 * c * u ^ 2 + c = 0) : 12 * u ^ 2 - 6 * c * u ≠ 0 := by
  have hs := quartic_cubic_root_sign hc h0 hp
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hs
  have : 0 < u ^ 2 := by positivity
  nlinarith

/-- The number `c u` is not `1 + 2 u²` when `|c| ≤ 1 / 2`. -/
theorem quartic_value_ne {c u : ℝ} (hc : |c| ≤ 1 / 2) : c * u ≠ 1 + 2 * u ^ 2 := by
  have hc' := abs_le.1 hc
  intro h
  nlinarith [sq_nonneg (u - c / 4), sq_nonneg c, sq_nonneg u]

/-- A point `(S, C)` of the unit circle with `C ≠ -1` is `(2 u / (1 + u²), (1 - u²) / (1 + u²))`
for a real number `u`, the tangent of the half angle. -/
theorem exists_halfTan {S C : ℝ} (hsq : S ^ 2 + C ^ 2 = 1) (hC : C ≠ -1) :
    ∃ u : ℝ, S = 2 * u / (1 + u ^ 2) ∧ C = (1 - u ^ 2) / (1 + u ^ 2) := by
  have hw : 1 + C ≠ 0 := fun h => hC (by linarith)
  have h1 : 1 + (S / (1 + C)) ^ 2 = 2 / (1 + C) := by
    field_simp
    linear_combination hsq
  refine ⟨S / (1 + C), ?_, ?_⟩
  · rw [h1]
    field_simp
  · rw [h1]
    field_simp
    linear_combination hsq

/-- The derivative of the second family in the coordinate `u = tan (θ / 2)`. -/
theorem quartic_crit_halfTan (c u : ℝ) :
    c * ((1 - u ^ 2) / (1 + u ^ 2)) + 2 * (2 * u / (1 + u ^ 2)) -
      2 * ((1 - u ^ 2) / (1 + u ^ 2)) * (2 * u / (1 + u ^ 2)) +
      2 * c * ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 - c =
      2 * (4 * u ^ 3 - 3 * c * u ^ 2 + c) / (1 + u ^ 2) ^ 2 := by
  have h : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The second derivative of the second family in the coordinate `u = tan (θ / 2)`. -/
theorem quartic_hess_halfTan (c u : ℝ) :
    2 * ((1 - u ^ 2) / (1 + u ^ 2)) - c * (2 * u / (1 + u ^ 2)) -
      4 * c * ((1 - u ^ 2) / (1 + u ^ 2)) * (2 * u / (1 + u ^ 2)) -
      4 * ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + 2 =
      ((12 * u ^ 2 - 6 * c * u) * (1 + u ^ 2) - 4 * u * (4 * u ^ 3 - 3 * c * u ^ 2 + c)) /
        (1 + u ^ 2) ^ 2 := by
  have h : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The value of the second family in the coordinate `u = tan (θ / 2)`. -/
theorem quartic_value_halfTan (c u : ℝ) :
    -2 * ((1 - u ^ 2) / (1 + u ^ 2)) + c * (2 * u / (1 + u ^ 2)) +
      c * ((1 - u ^ 2) / (1 + u ^ 2) * (2 * u / (1 + u ^ 2))) +
      ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 =
      (4 * u ^ 4 + 4 * c * u) / (1 + u ^ 2) ^ 2 - 1 := by
  have h : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The second derivative of the second family does not vanish at its critical points, when
`0 < |c| ≤ 1 / 2`. -/
theorem quartic_hess_ne {c S C : ℝ} (hc : |c| ≤ 1 / 2) (h0 : c ≠ 0) (hsq : S ^ 2 + C ^ 2 = 1)
    (hcrit : c * C + 2 * S - 2 * C * S + 2 * c * C ^ 2 - c = 0) :
    2 * C - c * S - 4 * c * C * S - 4 * C ^ 2 + 2 ≠ 0 := by
  by_cases hC : C = -1
  · rw [hC] at hsq ⊢
    have hS : S = 0 := by
      have h1 : S ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h1
    rw [hS]
    norm_num
  · obtain ⟨u, rfl, rfl⟩ := exists_halfTan hsq hC
    have hpos : (0 : ℝ) < (1 + u ^ 2) ^ 2 := by positivity
    rw [quartic_crit_halfTan, div_eq_zero_iff] at hcrit
    have hp : 4 * u ^ 3 - 3 * c * u ^ 2 + c = 0 := by
      rcases hcrit with h | h
      · linarith
      · exact absurd h hpos.ne'
    rw [quartic_hess_halfTan, hp, mul_zero, sub_zero]
    exact div_ne_zero (mul_ne_zero (quartic_cubic_root_simple hc h0 hp) (by positivity))
      hpos.ne'

/-- The critical values of the second family are pairwise distinct, when `0 < |c| ≤ 1 / 2`. -/
theorem quartic_value_inj {c S C S' C' : ℝ} (hc : |c| ≤ 1 / 2) (h0 : c ≠ 0)
    (hsq : S ^ 2 + C ^ 2 = 1) (hsq' : S' ^ 2 + C' ^ 2 = 1)
    (hcrit : c * C + 2 * S - 2 * C * S + 2 * c * C ^ 2 - c = 0)
    (hcrit' : c * C' + 2 * S' - 2 * C' * S' + 2 * c * C' ^ 2 - c = 0)
    (hv : -2 * C + c * S + c * (C * S) + C ^ 2 = -2 * C' + c * S' + c * (C' * S') + C' ^ 2) :
    S = S' ∧ C = C' := by
  have key : ∀ {S C : ℝ}, S ^ 2 + C ^ 2 = 1 → C = -1 → S = 0 := by
    intro S C hsq hC
    rw [hC] at hsq
    have h1 : S ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h1
  have hne : ∀ u : ℝ, (4 * u ^ 4 + 4 * c * u) / (1 + u ^ 2) ^ 2 - 1 ≠ 3 := by
    intro u h
    have hpos : (0 : ℝ) < (1 + u ^ 2) ^ 2 := by positivity
    have h1 : (4 * u ^ 4 + 4 * c * u) / (1 + u ^ 2) ^ 2 = 4 := by linarith
    rw [div_eq_iff hpos.ne'] at h1
    exact quartic_value_ne hc (by linarith)
  by_cases hC : C = -1 <;> by_cases hC' : C' = -1
  · exact ⟨by rw [key hsq hC, key hsq' hC'], by rw [hC, hC']⟩
  · exfalso
    have hS := key hsq hC
    obtain ⟨u, rfl, rfl⟩ := exists_halfTan hsq' hC'
    rw [quartic_value_halfTan, hC, hS] at hv
    exact hne u (by linarith)
  · exfalso
    have hS' := key hsq' hC'
    obtain ⟨u, rfl, rfl⟩ := exists_halfTan hsq hC
    rw [quartic_value_halfTan, hC', hS'] at hv
    exact hne u (by linarith)
  · obtain ⟨u, rfl, rfl⟩ := exists_halfTan hsq hC
    obtain ⟨u', rfl, rfl⟩ := exists_halfTan hsq' hC'
    have hpos : (0 : ℝ) < (1 + u ^ 2) ^ 2 := by positivity
    have hpos' : (0 : ℝ) < (1 + u' ^ 2) ^ 2 := by positivity
    rw [quartic_crit_halfTan, div_eq_zero_iff] at hcrit hcrit'
    have hp : 4 * u ^ 3 - 3 * c * u ^ 2 + c = 0 := by
      rcases hcrit with h | h
      · linarith
      · exact absurd h hpos.ne'
    have hp' : 4 * u' ^ 3 - 3 * c * u' ^ 2 + c = 0 := by
      rcases hcrit' with h | h
      · linarith
      · exact absurd h hpos'.ne'
    rw [quartic_cubic_root_unique hc h0 hp hp']
    exact ⟨rfl, rfl⟩

/-! ### Points of the circle -/

/-- The sine of the point `θ = π / 2`. -/
theorem sinCoord_point_quarter : sinCoord (point (1 / 4)) = 1 := by
  rw [sinCoord_point, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]

/-- The cosine of the point `θ = π / 2`. -/
theorem cosCoord_point_quarter : cosCoord (point (1 / 4)) = 0 := by
  rw [cosCoord_point, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- The sine of the point `θ = 0`. -/
theorem sinCoord_point_zero : sinCoord (point 0) = 0 := by
  rw [sinCoord_point, mul_zero, Real.sin_zero]

/-- The cosine of the point `θ = 0`. -/
theorem cosCoord_point_zero : cosCoord (point 0) = 1 := by
  rw [cosCoord_point, mul_zero, Real.cos_zero]

/-- The sine of the point `θ = π`. -/
theorem sinCoord_point_half : sinCoord (point (1 / 2)) = 0 := by
  rw [sinCoord_point, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]

/-- The cosine of the point `θ = π`. -/
theorem cosCoord_point_half : cosCoord (point (1 / 2)) = -1 := by
  rw [cosCoord_point, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]

/-- The points `θ = 0` and `θ = π` of the circle are distinct. -/
theorem point_zero_ne_point_half : point 0 ≠ point (1 / 2) := by
  intro h
  have h1 := congrArg cosCoord h
  rw [cosCoord_point_zero, cosCoord_point_half] at h1
  norm_num at h1

/-! ### The first family -/

section Cusp

variable (a : ℝ → ℝ) (t : ℝ)

/-- The value of the function `cuspFamily a t`. -/
theorem cuspFamily_apply (q : FlatTorus 1) :
    cuspFamily a t q = cosCoord q * (a t * sinCoord q + 1 - 2 * a t ^ 2) := by
  rw [cuspFamily, circleTrig_apply]
  ring

/-- The family `cuspFamily a` is smooth on the product of the circle and the line when `a` is
smooth. -/
theorem contMDiff_cuspFamily {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : FlatTorus 1 × ℝ => cuspFamily a p.2 p.1) :=
  contMDiff_circleTrig_family (contDiff_const.sub (contDiff_const.mul (ha.pow 2))) contDiff_const
    ha contDiff_const

/-- The critical points of `cuspFamily a t`. -/
theorem isCriticalPoint_cuspFamily_iff (q : FlatTorus 1) :
    IsCriticalPoint (𝓡 1) (cuspFamily a t) q ↔
      (2 * a t * sinCoord q + 1) * (sinCoord q - a t) = 0 := by
  rw [cuspFamily, isCriticalPoint_circleTrig_iff]
  have h := sinCoord_sq_add_cosCoord_sq q
  constructor <;> intro h' <;> linear_combination (-1 : ℝ) * h' + 2 * a t * h

/-- The non-degenerate critical points of `cuspFamily a t`. -/
theorem isNondegenerateCriticalPointB_cuspFamily_iff (q : FlatTorus 1) :
    IsNondegenerateCriticalPointB (𝓡 1) (cuspFamily a t) q ↔
      (2 * a t * sinCoord q + 1) * (sinCoord q - a t) = 0 ∧
        cosCoord q * (4 * a t * sinCoord q - 2 * a t ^ 2 + 1) ≠ 0 := by
  have hc := isCriticalPoint_cuspFamily_iff a t q
  rw [cuspFamily, isCriticalPoint_circleTrig_iff] at hc
  rw [cuspFamily, isNondegenerateCriticalPointB_circleTrig_iff]
  refine and_congr hc (not_congr ?_)
  constructor <;> intro h' <;> linear_combination (-1 : ℝ) * h'

variable {a t}

/-- For `9 / 10 ≤ a t` and `a t ≠ 1` every critical point of `cuspFamily a t` is
non-degenerate. -/
theorem isNondegenerateCriticalPointB_cuspFamily (h1 : 9 / 10 ≤ a t) (hne : a t ≠ 1)
    {q : FlatTorus 1} (hq : IsCriticalPoint (𝓡 1) (cuspFamily a t) q) :
    IsNondegenerateCriticalPointB (𝓡 1) (cuspFamily a t) q :=
  (isNondegenerateCriticalPointB_cuspFamily_iff a t q).2
    ⟨(isCriticalPoint_cuspFamily_iff a t q).1 hq,
      cusp_hess_ne h1 hne (sinCoord_sq_add_cosCoord_sq q)
        ((isCriticalPoint_cuspFamily_iff a t q).1 hq)⟩

/-- For `9 / 10 ≤ a t ≤ 11 / 10` the critical points of `cuspFamily a t` have pairwise distinct
critical values. -/
theorem injOn_cuspFamily (h1 : 9 / 10 ≤ a t) (h2 : a t ≤ 11 / 10) :
    InjOn (cuspFamily a t) {q | IsCriticalPoint (𝓡 1) (cuspFamily a t) q} := by
  intro q hq q' hq' hv
  rw [cuspFamily_apply, cuspFamily_apply] at hv
  obtain ⟨hs, hc⟩ := cusp_value_inj h1 h2 (sinCoord_sq_add_cosCoord_sq q)
    (sinCoord_sq_add_cosCoord_sq q') ((isCriticalPoint_cuspFamily_iff a t q).1 hq)
    ((isCriticalPoint_cuspFamily_iff a t q').1 hq') hv
  exact eq_of_sinCoord_eq_of_cosCoord_eq hs hc

/-- For `a t = 1` the point `θ = π / 2` is a critical point of `cuspFamily a t`. -/
theorem isCriticalPoint_cuspFamily_point (h : a t = 1) :
    IsCriticalPoint (𝓡 1) (cuspFamily a t) (point (1 / 4)) := by
  rw [isCriticalPoint_cuspFamily_iff, sinCoord_point_quarter, h]
  ring

/-- The point `θ = π / 2` is not a non-degenerate critical point of `cuspFamily a t`. -/
theorem not_isNondegenerateCriticalPointB_cuspFamily_point :
    ¬ IsNondegenerateCriticalPointB (𝓡 1) (cuspFamily a t) (point (1 / 4)) := by
  rw [isNondegenerateCriticalPointB_cuspFamily_iff, cosCoord_point_quarter, zero_mul]
  exact fun h => h.2 rfl

/-- For `a t = 1` every critical point of `cuspFamily a t` other than the point `θ = π / 2` is
non-degenerate. -/
theorem isNondegenerateCriticalPointB_cuspFamily_of_ne (h : a t = 1) {q : FlatTorus 1}
    (hq : IsCriticalPoint (𝓡 1) (cuspFamily a t) q) (hne : q ≠ point (1 / 4)) :
    IsNondegenerateCriticalPointB (𝓡 1) (cuspFamily a t) q := by
  have hc := (isCriticalPoint_cuspFamily_iff a t q).1 hq
  have hsq := sinCoord_sq_add_cosCoord_sq q
  refine (isNondegenerateCriticalPointB_cuspFamily_iff a t q).2 ⟨hc, ?_⟩
  rw [h] at hc ⊢
  rcases cusp_crit_cases hc with h1 | h1
  · exfalso
    apply hne
    have hC : cosCoord q = 0 := by
      have h2 : cosCoord q ^ 2 = 0 := by rw [h1] at hsq; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
    exact eq_of_sinCoord_eq_of_cosCoord_eq (by rw [h1, sinCoord_point_quarter])
      (by rw [hC, cosCoord_point_quarter])
  · have hS : sinCoord q = -1 / 2 := by linarith
    have hC : cosCoord q ≠ 0 := by
      intro h0
      rw [h0, hS] at hsq
      norm_num at hsq
    rw [hS]
    exact mul_ne_zero hC (by norm_num)

/-- The kernel of the Hessian of `cuspFamily a t` at the point `θ = π / 2` is spanned by any
non-zero vector. -/
theorem ker_chartHessianB_cuspFamily_point {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) :
    LinearMap.ker (chartHessianB (𝓡 1) (cuspFamily a t) (point (1 / 4)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
      Submodule.span ℝ {v} :=
  ker_chartHessianB_circleTrig _ _ _ _ _ (by rw [cosCoord_point_quarter]; ring) hv

/-- For `a t = 1` the third derivative of `cuspFamily a t` at the point `θ = π / 2`, in the
preferred chart and along the vector `v`, is `24 π³ (v 0)³`. -/
theorem iteratedDeriv_three_chart_cuspFamily_point (h : a t = 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    iteratedDeriv 3 (fun r : ℝ => cuspFamily a t ((extChartAt (𝓡 1) (point (1 / 4))).symm
      (extChartAt (𝓡 1) (point (1 / 4)) (point (1 / 4)) + r • v))) 0 =
      24 * Real.pi ^ 3 * v 0 ^ 3 := by
  rw [cuspFamily, iteratedDeriv_three_chart_circleTrig, sinCoord_point_quarter,
    cosCoord_point_quarter, h]
  ring

/-- The derivative in the parameter of the differential of `cuspFamily a t` at a point, on a
vector `v`. -/
theorem hasDerivAt_mfderiv_cuspFamily {a' s : ℝ} (ha : HasDerivAt a a' s) (q : FlatTorus 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun t : ℝ => (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (cuspFamily a t) q v : ℝ))
      (2 * Real.pi * (a' * (4 * a s * sinCoord q + 2 * cosCoord q ^ 2 - 1)) * v 0) s := by
  have h : @Eq (ℝ → ℝ) (fun t : ℝ => (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (cuspFamily a t) q v : ℝ))
      (fun t : ℝ => 2 * Real.pi * (2 * sinCoord q * a t ^ 2 + (2 * cosCoord q ^ 2 - 1) * a t -
        sinCoord q) * v 0) := by
    funext t
    change @Eq ℝ _ _
    rw [cuspFamily, mfderiv_circleTrig_apply]
    ring
  rw [h]
  have hb := (((ha.pow 2).const_mul (2 * sinCoord q)).add
    (ha.const_mul (2 * cosCoord q ^ 2 - 1))).sub_const (sinCoord q)
  refine ((hb.const_mul (2 * Real.pi)).mul_const (v 0)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

end Cusp

/-! ### The second family -/

/-- The value of the function `quarticFamily t`. -/
theorem quarticFamily_apply (t : ℝ) (q : FlatTorus 1) :
    quarticFamily t q = cosCoord q ^ 2 - 2 * cosCoord q +
      (t - 1 / 2) * (sinCoord q * (1 + cosCoord q)) := by
  rw [quarticFamily, circleTrig_apply]
  ring

/-- The family `quarticFamily` is smooth on the product of the circle and the line. -/
theorem contMDiff_quarticFamily :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : FlatTorus 1 × ℝ => quarticFamily p.2 p.1) :=
  contMDiff_circleTrig_family contDiff_const (contDiff_id.sub contDiff_const)
    (contDiff_id.sub contDiff_const) contDiff_const

/-- The critical points of `quarticFamily t`, in terms of the sine and the cosine. -/
theorem isCriticalPoint_quarticFamily_iff (t : ℝ) (q : FlatTorus 1) :
    IsCriticalPoint (𝓡 1) (quarticFamily t) q ↔
      (t - 1 / 2) * cosCoord q + 2 * sinCoord q - 2 * cosCoord q * sinCoord q +
        2 * (t - 1 / 2) * cosCoord q ^ 2 - (t - 1 / 2) = 0 := by
  rw [quarticFamily, isCriticalPoint_circleTrig_iff]
  constructor <;> intro h <;> linear_combination h

/-- For `0 < |t - 1 / 2| ≤ 1 / 2` every critical point of `quarticFamily t` is
non-degenerate. -/
theorem isNondegenerateCriticalPointB_quarticFamily {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 2)
    (hne : t - 1 / 2 ≠ 0) {q : FlatTorus 1}
    (hq : IsCriticalPoint (𝓡 1) (quarticFamily t) q) :
    IsNondegenerateCriticalPointB (𝓡 1) (quarticFamily t) q := by
  have hc := (isCriticalPoint_quarticFamily_iff t q).1 hq
  rw [quarticFamily, isNondegenerateCriticalPointB_circleTrig_iff]
  refine ⟨by linear_combination hc, fun h => ?_⟩
  exact quartic_hess_ne ht hne (sinCoord_sq_add_cosCoord_sq q) hc (by linear_combination h)

/-- For `0 < |t - 1 / 2| ≤ 1 / 2` the critical values of `quarticFamily t` are pairwise
distinct. -/
theorem injOn_quarticFamily {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 2) (hne : t - 1 / 2 ≠ 0) :
    InjOn (quarticFamily t) {q | IsCriticalPoint (𝓡 1) (quarticFamily t) q} := by
  intro q hq q' hq' hv
  rw [quarticFamily, circleTrig_apply, circleTrig_apply] at hv
  obtain ⟨hs, hc⟩ := quartic_value_inj ht hne (sinCoord_sq_add_cosCoord_sq q)
    (sinCoord_sq_add_cosCoord_sq q') ((isCriticalPoint_quarticFamily_iff t q).1 hq)
    ((isCriticalPoint_quarticFamily_iff t q').1 hq') (by linear_combination hv)
  exact eq_of_sinCoord_eq_of_cosCoord_eq hs hc

/-- The critical points of `quarticFamily (1 / 2)` are the points with sine zero. -/
theorem isCriticalPoint_quarticFamily_half_iff (q : FlatTorus 1) :
    IsCriticalPoint (𝓡 1) (quarticFamily (1 / 2)) q ↔ sinCoord q = 0 := by
  rw [quarticFamily, isCriticalPoint_circleTrig_iff]
  have hsq := sinCoord_sq_add_cosCoord_sq q
  constructor
  · intro h
    have h1 : sinCoord q * (1 - cosCoord q) = 0 := by linear_combination (1 / 2 : ℝ) * h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · have hC : cosCoord q = 1 := by linarith
      rw [hC] at hsq
      have h3 : sinCoord q ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  · intro h
    rw [h]
    ring

/-- The non-degenerate critical points of `quarticFamily (1 / 2)` are the points with sine zero
and cosine `-1`. -/
theorem isNondegenerateCriticalPointB_quarticFamily_half_iff (q : FlatTorus 1) :
    IsNondegenerateCriticalPointB (𝓡 1) (quarticFamily (1 / 2)) q ↔
      sinCoord q = 0 ∧ cosCoord q = -1 := by
  have hc := isCriticalPoint_quarticFamily_half_iff q
  rw [quarticFamily, isCriticalPoint_circleTrig_iff] at hc
  rw [quarticFamily, isNondegenerateCriticalPointB_circleTrig_iff, hc]
  have hsq := sinCoord_sq_add_cosCoord_sq q
  constructor
  · rintro ⟨hS, hH⟩
    refine ⟨hS, ?_⟩
    rw [hS] at hsq hH
    have h1 : (cosCoord q - 1) * (cosCoord q + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exfalso
      apply hH
      have hC : cosCoord q = 1 := by linarith
      rw [hC]
      ring
    · linarith
  · rintro ⟨hS, hC⟩
    refine ⟨hS, ?_⟩
    rw [hS, hC]
    norm_num

/-- The kernel of the Hessian of `quarticFamily (1 / 2)` at a point with sine zero and cosine one
is spanned by any non-zero vector. -/
theorem ker_chartHessianB_quarticFamily_half {q : FlatTorus 1} (hs : sinCoord q = 0)
    (hc : cosCoord q = 1) {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) :
    LinearMap.ker (chartHessianB (𝓡 1) (quarticFamily (1 / 2)) q :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
      Submodule.span ℝ {v} :=
  ker_chartHessianB_circleTrig _ _ _ _ _ (by rw [hs, hc]; ring) hv

/-- A point with sine zero at which the kernel of the Hessian of `quarticFamily (1 / 2)` contains
a non-zero vector has cosine one. -/
theorem cosCoord_eq_one_of_mem_ker_quarticFamily_half {q : FlatTorus 1} (hs : sinCoord q = 0)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0)
    (hker : v ∈ LinearMap.ker (chartHessianB (𝓡 1) (quarticFamily (1 / 2)) q :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :
    cosCoord q = 1 := by
  have h := hessian_eq_zero_of_mem_ker_circleTrig _ _ _ _ q hv hker
  have hsq := sinCoord_sq_add_cosCoord_sq q
  rw [hs] at h hsq
  have h1 : cosCoord q ^ 2 = 1 := by linarith
  linarith

/-- The third derivative of `quarticFamily (1 / 2)` at a point with sine zero, in the preferred
chart and along any vector, vanishes. -/
theorem iteratedDeriv_three_chart_quarticFamily_half {q : FlatTorus 1} (hs : sinCoord q = 0)
    (v : EuclideanSpace ℝ (Fin 1)) :
    iteratedDeriv 3 (fun r : ℝ => quarticFamily (1 / 2) ((extChartAt (𝓡 1) q).symm
      (extChartAt (𝓡 1) q q + r • v))) 0 = 0 := by
  rw [quarticFamily, iteratedDeriv_three_chart_circleTrig, hs]
  ring

/-- The derivative in the parameter of the differential of `quarticFamily t` at a point, on a
vector `v`. -/
theorem hasDerivAt_mfderiv_quarticFamily (s : ℝ) (q : FlatTorus 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun t : ℝ => (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (quarticFamily t) q v : ℝ))
      (2 * Real.pi * ((2 * cosCoord q - 1) * (cosCoord q + 1)) * v 0) s := by
  have h : @Eq (ℝ → ℝ) (fun t : ℝ => (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (quarticFamily t) q v : ℝ))
      (fun t : ℝ => 2 * Real.pi * ((2 * cosCoord q ^ 2 + cosCoord q - 1) * (t - 1 / 2) +
        (2 * sinCoord q - 2 * cosCoord q * sinCoord q)) * v 0) := by
    funext t
    change @Eq ℝ _ _
    rw [quarticFamily, mfderiv_circleTrig_apply]
    ring
  rw [h]
  have hb := ((((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).const_mul
    (2 * cosCoord q ^ 2 + cosCoord q - 1)).add_const
    (2 * sinCoord q - 2 * cosCoord q * sinCoord q))
  refine ((hb.const_mul (2 * Real.pi)).mul_const (v 0)).congr_deriv ?_
  ring

end FlatTorus

end Manifold
