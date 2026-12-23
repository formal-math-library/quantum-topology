/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.TorusSkein

/-!
# Building and reading the predicate `IsSlopePowerSum`

The element `P_x` is used through two lemmas: a decorated power sum is such an element where the
powers `s^(2 j)` up to its multiplicity differ from `1`, and every such element is a decorated power
sum.  A parameter none of whose non-zero powers is `1` meets the condition for every vector.

## Main statements

* `SkeinStructure.isSlopePowerSum_decorate`: a decorated power sum is the `P_x` of its vector.
* `SkeinStructure.exists_decorate_of_isSlopePowerSum`: every `P_x` is a decorated power sum.
* `SkeinStructure.pow_two_mul_ne_one`: the condition on `s` for a parameter of infinite order.
-/

noncomputable section

namespace SkeinStructure

open Matrix Homfly Homfly.TorusAlgebra

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The gcd of `k` times a column of a matrix of `SL₂(ℤ)` is `k`. -/
theorem gcd_mul_firstColumn (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ) :
    Int.gcd ((k : ℤ) * γ 0 0) ((k : ℤ) * γ 1 0) = k := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1
    ⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩]
  simp

/-- For `k > 0`, and `s^(2 j) ≠ 1` for `1 ≤ j ≤ k`, the curve of class `γ (1, 0)` decorated by
`P_k` is `P_x`, `x = k γ (1, 0)`. -/
theorem isSlopePowerSum_decorate (γ : SpecialLinearGroup (Fin 2) ℤ) {k : ℕ} (hk : 0 < k)
    {x : ℤ × ℤ} (hx : x = ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0))
    (hs : ∀ j : ℕ, 0 < j → j ≤ k → (s : K) ^ (2 * j) ≠ 1) :
    IsSlopePowerSum v s x (decorate _ _ _ γ (FramedAnnulus.powerSum v s k)) := by
  refine ⟨fun j hj hjx => hs j hj ?_, γ, k, hk, hx, rfl⟩
  subst hx
  exact hjx.trans (gcd_mul_firstColumn γ k).le

variable {v s}

/-- An element `P_x` is a curve of class `γ (1, 0)` decorated by `P_k`, where `x = k γ (1, 0)`. -/
theorem exists_decorate_of_isSlopePowerSum {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s x P) :
    ∃ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), 0 < k ∧
      x = ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) ∧
      P = decorate _ _ _ γ (FramedAnnulus.powerSum v s k) :=
  h.2

/-- If no non-zero power of the unit `s` is `1`, no `s^(2 j)` with `j > 0` is `1`. -/
theorem pow_two_mul_ne_one (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (j : ℕ)
    (hj : 0 < j) : (s : K) ^ (2 * j) ≠ 1 := fun h =>
  hs (2 * j : ℕ) (by omega) (Units.ext (by rw [zpow_natCast]; simpa using h))

end SkeinStructure

end
