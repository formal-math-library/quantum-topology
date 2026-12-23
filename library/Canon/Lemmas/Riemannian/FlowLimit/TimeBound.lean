/-
The time integral of a power of a function that blows up by a Riccati inequality.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Powers of a function with a Riccati inequality

If `r ≥ ρ > 0` and `r' ≥ (2/3) r² - C r^(2-a)`, then `r^(1-a)` is at most the time derivative of
`-(3/a) r^(-a) + C₀ t`, with `C₀` independent of `r`: so its time integral is bounded, and the
tail of the integral after `s` is at most `(3/a) r(s)^(-a) + C₀ (T - s)`. For the scalar curvature
of a pinched Ricci flow in dimension three this makes every rate `O(R^(1-a))` integrable.
-/

open Real

namespace SmoothLimit

/-- The function whose time derivative dominates `r^(1-a)`. -/
noncomputable def powerPotential (a C₀ : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  C₀ * t - 3 / a * r t ^ (-a)

/-- The pointwise inequality behind the time integral bound. -/
theorem exists_hasDerivAt_powerPotential {a : ℝ} (ha : 0 < a) (C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (r : ℝ → ℝ) (r' t : ℝ), ρ ≤ r t → HasDerivAt r r' t →
      2 / 3 * r t ^ 2 - C * r t ^ (2 - a) ≤ r' →
        ∃ d, HasDerivAt (powerPotential a C₀ r) d t ∧ r t ^ (1 - a) ≤ d := by
  set M : ℝ := max ρ ((3 * |C|) ^ a⁻¹) with hM
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := ρ) (b := M)).exists_bound_of_continuousOn
    (f := fun x : ℝ => x ^ (1 - 2 * a)) fun x hx =>
      (continuousAt_rpow_const x _ (Or.inl (hρ.trans_le hx.1).ne')).continuousWithinAt
  refine ⟨3 * |C| * |B|, by positivity, fun r r' t hr hd hle => ?_⟩
  have hx : 0 < r t := hρ.trans_le hr
  refine ⟨_, ((hasDerivAt_id' t).const_mul _).sub
    ((hd.rpow_const (p := -a) (Or.inl hx.ne')).const_mul (3 / a)), ?_⟩
  set x := r t with hxdef
  have e1 : x ^ (-a - 1) * x ^ 2 = x ^ (1 - a) := by
    rw [← rpow_natCast x 2, ← rpow_add hx]; congr 1; push_cast; ring
  have e2 : x ^ (-a - 1) * x ^ (2 - a) = x ^ (1 - 2 * a) := by
    rw [← rpow_add hx]; congr 1; ring
  have key : 3 * |C| * x ^ (1 - 2 * a) ≤ x ^ (1 - a) + 3 * |C| * |B| := by
    have hp : 0 < x ^ (1 - a) := rpow_pos_of_pos hx _
    rcases le_total x M with h | h
    · have : x ^ (1 - 2 * a) ≤ |B| :=
        le_trans (le_abs_self _) ((hB x ⟨hr, h⟩).trans (le_abs_self B))
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * |C|)]
    · have h1 : 3 * |C| ≤ x ^ a := by
        refine le_trans ?_ (rpow_le_rpow (by positivity) ((le_max_right _ _).trans h) ha.le)
        rw [rpow_inv_rpow (by positivity) ha.ne']
      have h2 : x ^ (1 - a) = x ^ a * x ^ (1 - 2 * a) := by
        rw [← rpow_add hx]; congr 1; ring
      have h3 := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hx (1 - 2 * a)).le
      have : 0 ≤ 3 * |C| * |B| := by positivity
      linarith
  have hq : 0 ≤ x ^ (-a - 1) := (rpow_pos_of_pos hx _).le
  have h4 := mul_le_mul_of_nonneg_left hle hq
  have h5 : C * x ^ (1 - 2 * a) ≤ |C| * x ^ (1 - 2 * a) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_pos_of_pos hx _).le
  have h6 : x ^ (-a - 1) * (2 / 3 * x ^ 2 - C * x ^ (2 - a)) =
      2 / 3 * x ^ (1 - a) - C * x ^ (1 - 2 * a) := by
    rw [← e1, ← e2]; ring
  rw [h6] at h4
  have h7 : 3 / a * (r' * -a * x ^ (-a - 1)) = -3 * (x ^ (-a - 1) * r') := by
    field_simp
  rw [h7]
  linarith

/-- The potential increases by at most the power of the earlier value and the elapsed time. -/
theorem powerPotential_sub_le {a C₀ : ℝ} (ha : 0 < a) {r : ℝ → ℝ} {s t : ℝ} (hr : 0 ≤ r t) :
    powerPotential a C₀ r t - powerPotential a C₀ r s ≤ 3 / a * r s ^ (-a) + C₀ * (t - s) := by
  have : 0 ≤ 3 / a * r t ^ (-a) := mul_nonneg (by positivity) (rpow_nonneg hr _)
  simp only [powerPotential]
  linarith

end SmoothLimit
