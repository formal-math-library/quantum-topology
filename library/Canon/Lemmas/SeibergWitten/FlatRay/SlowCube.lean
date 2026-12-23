/-
The length of the field along a flat ray, far from the start of the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AlongRay

/-!
# The length of the field far from the start of a flat ray

In coordinates whose unit is small compared with the distance from the start of the ray, the length
of the field is nearly constant along the ray.

## Main results

* `SeibergWitten.FlatRay.slowCube_bounds`: the values are near `a`.
* `SeibergWitten.FlatRay.abs_iteratedDeriv_slowCube_le`: the derivatives are small.
* `SeibergWitten.FlatRay.isFlatProfile_slowCube`: the profile is flat.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {a θ t : ℝ}

/-- The profile is smooth. -/
theorem contDiff_slowCube : ContDiff ℝ ∞ (slowCube a θ) := by
  unfold slowCube
  fun_prop

/-- **The profile is nearly constant.** -/
theorem slowCube_bounds (ha : 0 ≤ a) (h : |θ * t| ≤ 1 / 12) :
    3 / 4 * a ≤ slowCube a θ t ∧ slowCube a θ t ≤ 3 / 2 * a := by
  have h1 := abs_le.1 h
  have h2 : (11 / 12 : ℝ) ^ 3 ≤ (1 + θ * t) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h3 : (1 + θ * t) ^ 3 ≤ (13 / 12 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  unfold slowCube
  constructor <;> nlinarith

/-- **The derivatives of the profile** are small. -/
theorem abs_iteratedDeriv_slowCube_le (ha : 0 ≤ a) (h : |θ * t| ≤ 1 / 12) (hθ : |θ| ≤ 1 / 12)
    {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4) : |iteratedDeriv n (slowCube a θ) t| ≤ 4 * a * |θ| := by
  have hb (m : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => (1 + θ * t) ^ m)
      (m * (1 + θ * t) ^ (m - 1) * θ) t := by
    simpa using ((((hasDerivAt_id t).const_mul θ).const_add 1).fun_pow m)
  have h1 : deriv (slowCube a θ) = fun t => 3 * a * θ * (1 + θ * t) ^ 2 := by
    funext t
    rw [show slowCube a θ = fun t => a * (1 + θ * t) ^ 3 from rfl, ((hb 3 t).const_mul a).deriv]
    push_cast
    ring
  have h2 : deriv (fun t => 3 * a * θ * (1 + θ * t) ^ 2) = fun t => 6 * a * θ ^ 2 * (1 + θ * t) := by
    funext t
    rw [((hb 2 t).const_mul _).deriv]
    push_cast
    ring
  have h3 : deriv (fun t => 6 * a * θ ^ 2 * (1 + θ * t)) = fun _ => 6 * a * θ ^ 3 := by
    funext t
    have := ((hb 1 t).const_mul (6 * a * θ ^ 2)).deriv
    simp only [pow_one] at this
    rw [this]
    push_cast
    ring
  have h0 := abs_le.1 h
  have h4 : |1 + θ * t| ≤ 13 / 12 := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : 0 ≤ a * |θ| := by positivity
  have h6 := abs_nonneg θ
  interval_cases n
  · rw [iteratedDeriv_one, h1, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 3 * a)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h4 2]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ 6 * a)]
    have : |θ| * |1 + θ * t| ≤ 1 / 12 * (13 / 12) := mul_le_mul hθ h4 (abs_nonneg _) (by norm_num)
    nlinarith
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ 6 * a)]
    have : |θ| ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ h6 hθ 2
    nlinarith
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]
    simp only [deriv_const', abs_zero]
    positivity

/-- The profile in a disc. -/
theorem isFlatProfile_slowCube {δ M : ℝ} (ha : 0 ≤ a) (hδ : 3 / 2 * a ≤ δ) (hθ : |θ| ≤ 1 / 12)
    (hM : |θ| * M ≤ 1 / 12) : IsFlatProfile δ M (slowCube a θ) where
  contDiff := contDiff_slowCube
  abs_iteratedDeriv_le t ht n hn := by
    have h : |θ * t| ≤ 1 / 12 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht.le (abs_nonneg θ)).trans hM
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have := slowCube_bounds ha h
      rw [iteratedDeriv_zero, abs_of_nonneg (by linarith)]
      linarith
    · refine (abs_iteratedDeriv_slowCube_le ha h hθ hn0 hn).trans ?_
      nlinarith [abs_nonneg θ]

end SeibergWitten.FlatRay
