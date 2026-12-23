import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Polynomials
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination

/-!
# The second entry of a wide edge in one variable

If the two sums and products of the ends of a wide edge are affine in a variable `z`, the sum of
the incoming ones with slope `1`, then `u₂` has degree `n - 1` in `z` with top coefficient
`-(n + 1)`.
-/

noncomputable section

open Polynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {R : Type*} [CommRing R]

lemma coeff_affine_mul (c d : R) (p : R[X]) (j : ℕ) :
    ((C c + C d * X) * p).coeff (j + 1) = c * p.coeff (j + 1) + d * p.coeff j := by
  rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul]

/-- The top coefficient of the power sum of affine arguments. -/
lemma coeff_powerSum_affine (t p₀ p₁ : R) : ∀ m j : ℕ,
    (powerSum (C t + C 1 * X) (C p₀ + C p₁ * X) m).coeff (m + j) =
      if j = 0 then (if m = 0 then 2 else 1) else 0
  | 0, j => by
    cases j <;> simp [powerSum, show (2 : R[X]) = C 2 from rfl]
  | 1, j => by
    rcases j with _ | j <;> simp [powerSum, coeff_X, add_comm 1]
  | m + 2, j => by
    have h1 := coeff_powerSum_affine t p₀ p₁ (m + 1)
    have h0 := coeff_powerSum_affine t p₀ p₁ m
    rw [powerSum, coeff_sub, show m + 2 + j = (m + 1 + j) + 1 by omega, coeff_affine_mul,
      coeff_affine_mul, show m + 1 + j + 1 = m + 1 + (j + 1) by omega, h1, h1,
      show m + 1 + (j + 1) = m + (j + 2) by omega, h0,
      show m + 1 + j = m + (j + 1) by omega, h0]
    simp

/-- The top coefficient of `u₂` of affine arguments. -/
lemma coeff_powerSumDiffProd_affine (t p₀ p₁ q₀ q₁ : R) : ∀ m j : ℕ,
    (powerSumDiffProd (C t + C 1 * X) (C p₀ + C p₁ * X) (C q₀ + C q₁ * X) (m + 2)).coeff (m + j) =
      if j = 0 then -((m : R) + 2) else 0
  | 0, j => by
    rcases j with _ | j <;> simp [powerSumDiffProd, powerSum, show (2 : R[X]) = C 2 from rfl]
  | 1, j => by
    have h := coeff_powerSumDiffProd_affine t p₀ p₁ q₀ q₁ 0
    rw [powerSumDiffProd, show powerSumDiffProd (C t + C 1 * X) (C p₀ + C p₁ * X)
      (C q₀ + C q₁ * X) 1 = 0 from rfl, mul_zero, sub_zero, coeff_sub,
      show 1 + j = (0 + j) + 1 by omega, coeff_affine_mul, show 0 + j + 1 = 0 + (j + 1) by omega,
      h, h, show 0 + (j + 1) = 1 + j by omega, coeff_powerSum_affine t p₀ p₁ 1 j]
    rcases j with _ | j <;> simp
    ring
  | m + 2, j => by
    have h1 := coeff_powerSumDiffProd_affine t p₀ p₁ q₀ q₁ (m + 1)
    have h0 := coeff_powerSumDiffProd_affine t p₀ p₁ q₀ q₁ m
    rw [powerSumDiffProd, coeff_sub, coeff_sub, show m + 2 + j = (m + 1 + j) + 1 by omega,
      coeff_affine_mul, coeff_affine_mul, show m + 1 + j + 1 = m + 1 + (j + 1) by omega, h1, h1,
      show m + 1 + (j + 1) = m + (j + 2) by omega, h0,
      show m + 1 + j = m + (j + 1) by omega, h0,
      show m + (j + 2) = m + 2 + j by omega, coeff_powerSum_affine t p₀ p₁ (m + 2) j]
    rcases j with _ | j <;> simp
    ring

variable {σ : Type}

/-- The monic multiple of `u₂` of affine arguments: for `n = k + 1` it has degree `k`. -/
lemma monic_scaled_powerSumDiffProd (t p₀ p₁ q₀ q₁ : MvPolynomial σ ℚ) (k : ℕ) :
    let u := C (MvPolynomial.C (-((k : ℚ) + 2)⁻¹)) *
      powerSumDiffProd (C t + C 1 * X) (C p₀ + C p₁ * X) (C q₀ + C q₁ * X) (k + 2)
    u.Monic ∧ u.natDegree = k := by
  intro u
  have hc : ∀ j, u.coeff (k + j) = if j = 0 then 1 else 0 := fun j => by
    rw [coeff_C_mul, coeff_powerSumDiffProd_affine]
    split
    · rw [show -((k : MvPolynomial σ ℚ) + 2) = MvPolynomial.C (-((k : ℚ) + 2)) by
        simp [map_ofNat], ← map_mul, neg_mul_neg, inv_mul_cancel₀ (by positivity), map_one]
    · rw [mul_zero]
  have hle : u.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    obtain ⟨j, rfl⟩ : ∃ j, N = k + (j + 1) := ⟨N - k - 1, by omega⟩
    rw [hc, if_neg (Nat.succ_ne_zero j)]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one k hle (by simpa using hc 0),
    le_antisymm hle (le_natDegree_of_ne_zero (by
      rw [show u.coeff k = 1 by simpa using hc 0]; exact one_ne_zero))⟩

/-- Along `a = b' = 0`, `c = -1`, `d = 1` the two second entries at an antiparallel bigon differ in
the coefficient below the top by `-(n + 1)`. -/
lemma coeff_powerSumDiffProd_bigon (k : ℕ) :
    (powerSumDiffProd (X + 1) 0 X (k + 3) - powerSumDiffProd X 0 (-(X + 1)) (k + 3) :
        ℚ[X]).coeff k =
      -((k : ℚ) + 3) := by
  set D₁ : ℚ[X] := powerSumDiffProd (X + 1) 0 X (k + 3)
  set D₂ : ℚ[X] := powerSumDiffProd X 0 (-(X + 1)) (k + 3)
  have e₀ : ∀ T : ℚ[X], powerSum T 0 (k + 3) = T ^ (k + 3) := fun T => by
    simpa using powerSum_add_mul T 0 (k + 3)
  have e₁ : -(X * D₁) = (X + 1) ^ (k + 3) - X ^ (k + 3) - 1 := by
    have h := sub_mul_powerSumDiffProd (X + 1 : ℚ[X]) 0 X (k + 3)
    have hg : powerSum (X + 1 : ℚ[X]) X (k + 3) = X ^ (k + 3) + 1 := by
      simpa using powerSum_add_mul (X : ℚ[X]) 1 (k + 3)
    rw [e₀, hg] at h
    linear_combination h
  have e₂ : (X + 1) * D₂ = X ^ (k + 3) - (X + 1) ^ (k + 3) - (-1) ^ (k + 3) := by
    have h := sub_mul_powerSumDiffProd (X : ℚ[X]) 0 (-(X + 1)) (k + 3)
    have hg : powerSum (X : ℚ[X]) (-(X + 1)) (k + 3) = (X + 1) ^ (k + 3) + (-1) ^ (k + 3) := by
      have := powerSum_add_mul (X + 1 : ℚ[X]) (-1) (k + 3)
      rwa [show (X : ℚ[X]) + 1 + -1 = X by ring, mul_neg_one] at this
    rw [e₀, hg] at h
    linear_combination h
  have hk : ((-1) ^ (k + 3) : ℚ[X]) = C ((-1) ^ (k + 3)) := by simp
  have h₁ : D₁.coeff k = -((k + 3).choose (k + 1) : ℚ) := by
    have := congrArg (fun p : ℚ[X] => p.coeff (k + 1)) e₁
    simp only [coeff_neg, coeff_X_mul, coeff_sub, coeff_X_add_one_pow, coeff_X_pow, coeff_one,
      show k + 1 ≠ k + 3 by omega, Nat.succ_ne_zero, if_false, sub_zero] at this
    linarith
  have hd : D₂.coeff (k + 2) = 0 := by
    have := coeff_powerSumDiffProd_affine (0 : ℚ) 0 0 (-1) (-1) (k + 1) 1
    simpa [D₂, show (-(X + 1) : ℚ[X]) = C (-1) + C (-1) * X by simp] using this
  have h₂ : ∀ i, D₂.coeff (i + 1) + D₂.coeff i =
      (if i + 1 = k + 3 then 1 else 0) - ((k + 3).choose (i + 1) : ℚ) := fun i => by
    have := congrArg (fun p : ℚ[X] => p.coeff (i + 1)) e₂
    simp only [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_sub, coeff_X_add_one_pow,
      coeff_X_pow, hk, coeff_C, Nat.succ_ne_zero, if_false, sub_zero] at this
    linarith
  have h₂₁ := h₂ (k + 1)
  have h₂₀ := h₂ k
  rw [if_neg (by omega), show (k + 3).choose (k + 1 + 1) = k + 3 by
    rw [show k + 3 = k + 2 + 1 from rfl, Nat.choose_succ_self_right], hd] at h₂₁
  rw [if_neg (by omega)] at h₂₀
  rw [coeff_sub, h₁]
  push_cast at h₂₁
  linarith

end Canon.LinkHomology.KhovanovRozansky
