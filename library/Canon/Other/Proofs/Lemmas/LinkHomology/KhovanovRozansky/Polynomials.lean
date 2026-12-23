import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Polynomials
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The identities behind the edge factorizations and `χ₀`, `χ₁`

The recursions give the divided differences; hence both factorizations at a crossing have
potential `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`, and `χ₀`, `χ₁` commute with their differentials.
-/

namespace Canon.LinkHomology.KhovanovRozansky
variable {R : Type*} [CommRing R]

lemma powerSum_add_mul (x y : R) : ∀ m, powerSum (x + y) (x * y) m = x ^ m + y ^ m
  | 0 => by simp [powerSum]; norm_num
  | 1 => by simp [powerSum]
  | m + 2 => by
    rw [powerSum, powerSum_add_mul x y (m + 1), powerSum_add_mul x y m]; ring

lemma sub_mul_powerSumDiffSum (s t p : R) : ∀ m,
    (s - t) * powerSumDiffSum s t p m = powerSum s p m - powerSum t p m
  | 0 => by simp [powerSumDiffSum, powerSum]
  | 1 => by simp [powerSumDiffSum, powerSum]
  | m + 2 => by
    have h1 := sub_mul_powerSumDiffSum s t p (m + 1)
    have h0 := sub_mul_powerSumDiffSum s t p m
    simp only [powerSumDiffSum, powerSum]
    linear_combination t * h1 - p * h0

lemma sub_mul_powerSumDiffProd (t p q : R) : ∀ m,
    (p - q) * powerSumDiffProd t p q m = powerSum t p m - powerSum t q m
  | 0 => by simp [powerSumDiffProd, powerSum]
  | 1 => by simp [powerSumDiffProd, powerSum]
  | m + 2 => by
    have h1 := sub_mul_powerSumDiffProd t p q (m + 1)
    have h0 := sub_mul_powerSumDiffProd t p q m
    simp only [powerSumDiffProd, powerSum]
    linear_combination t * h1 - q * h0

/-- The divided difference in the product is symmetric. -/
lemma powerSumDiffProd_comm (t p q : R) : ∀ m, powerSumDiffProd t p q m = powerSumDiffProd t q p m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [powerSumDiffProd, powerSumDiffProd, powerSumDiffProd_comm t p q (m + 1),
      powerSumDiffProd_comm t p q m]
    linear_combination -sub_mul_powerSumDiffProd t q p m

lemma sub_mul_arcPolynomial (n : ℕ) (x y : R) :
    (x - y) * arcPolynomial n x y = x ^ (n + 1) - y ^ (n + 1) := by
  rw [arcPolynomial]
  have := geom_sum₂_mul x y (n + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [← this, mul_comm]

lemma arcPolynomial_comm (n : ℕ) (x y : R) : arcPolynomial n x y = arcPolynomial n y x := by
  rw [arcPolynomial, arcPolynomial, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hk', mul_comm]

lemma crossCoeff_spec (x₁ x₂ x₃ x₄ : R) : ∀ m,
    (x₁ - x₄) * crossCoeff x₁ x₂ x₃ x₄ (m + 1) =
      powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (m + 1) +
        x₁ * powerSumDiffProd (x₃ + x₄) (x₁ * x₂) (x₃ * x₄) (m + 1) - arcPolynomial m x₂ x₃
  | 0 => by simp [crossCoeff, powerSumDiffSum, powerSumDiffProd, arcPolynomial]
  | 1 => by
    simp [crossCoeff, powerSumDiffSum, powerSumDiffProd, powerSum, arcPolynomial,
      Finset.sum_range_succ]
    ring
  | m + 2 => by
    have h1 := crossCoeff_spec x₁ x₂ x₃ x₄ (m + 1)
    have h0 := crossCoeff_spec x₁ x₂ x₃ x₄ m
    have hs := powerSum_add_mul x₁ x₂ (m + 2)
    have ht : powerSum (x₃ + x₄) (x₁ * x₂) (m + 1) = powerSum (x₁ + x₂) (x₁ * x₂) (m + 1) -
        (x₁ + x₂ - x₃ - x₄) * powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (m + 1) := by
      linear_combination sub_mul_powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (m + 1)
    have hr : arcPolynomial (m + 2) x₂ x₃ = (x₃ + x₄) * arcPolynomial (m + 1) x₂ x₃ - x₃ * x₄ *
      arcPolynomial m x₂ x₃ + x₂ ^ (m + 1) * (x₂ - x₄) := by
      have e : ∀ k, arcPolynomial (k + 1) x₂ x₃ = x₂ ^ (k + 1) + x₃ * arcPolynomial k x₂ x₃ := by
        intro k
        rw [arcPolynomial, arcPolynomial, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          add_comm, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
        rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]
        ring
      rw [e (m + 1), e m]; ring
    show (x₁ - x₄) * crossCoeff x₁ x₂ x₃ x₄ (m + 1 + 2) = _
    have hp := powerSum_add_mul x₁ x₂ (m + 1)
    simp only [crossCoeff, powerSumDiffSum, powerSumDiffProd] at h1 h0 ⊢
    linear_combination (x₃ + x₄) * h1 - x₃ * x₄ * h0 + hr + x₁ * ht + (x₁ : R) * hp - hs

lemma arcPolynomial_potential (n : ℕ) (x₁ x₂ x₃ x₄ : R) :
    arcPolynomial n x₁ x₄ * (x₁ - x₄) + arcPolynomial n x₂ x₃ * (x₂ - x₃) =
      x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1) := by
  linear_combination sub_mul_arcPolynomial n x₁ x₄ + sub_mul_arcPolynomial n x₂ x₃

lemma wideEdge_potential (n : ℕ) (x₁ x₂ x₃ x₄ : R) :
    wideEdgeFirst n x₁ x₂ x₃ x₄ * (x₁ + x₂ - x₃ - x₄) +
        wideEdgeSecond n x₁ x₂ x₃ x₄ * (x₁ * x₂ - x₃ * x₄) =
      x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1) := by
  have h₁ := sub_mul_powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (n + 1)
  have h₂ := sub_mul_powerSumDiffProd (x₃ + x₄) (x₁ * x₂) (x₃ * x₄) (n + 1)
  rw [wideEdgeFirst, wideEdgeSecond]
  linear_combination h₁ + h₂ + powerSum_add_mul x₁ x₂ (n + 1) - powerSum_add_mul x₃ x₄ (n + 1)

/-- The matrices `P₀`, `P₁` of the factorization of two arcs. -/
def arcMatrices (n : ℕ) (x₁ x₂ x₃ x₄ : R) : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![!![arcPolynomial n x₁ x₄, x₂ - x₃; arcPolynomial n x₂ x₃, x₄ - x₁],
    !![x₁ - x₄, x₂ - x₃; arcPolynomial n x₂ x₃, -arcPolynomial n x₁ x₄]]

/-- The matrices `Q₁`, `Q₂` of the factorization of a wide edge. -/
def wideMatrices (n : ℕ) (x₁ x₂ x₃ x₄ : R) : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![!![wideEdgeFirst n x₁ x₂ x₃ x₄, x₁ * x₂ - x₃ * x₄;
      wideEdgeSecond n x₁ x₂ x₃ x₄, x₃ + x₄ - x₁ - x₂],
    !![x₁ + x₂ - x₃ - x₄, x₁ * x₂ - x₃ * x₄;
      wideEdgeSecond n x₁ x₂ x₃ x₄, -wideEdgeFirst n x₁ x₂ x₃ x₄]]

lemma arcPolynomial_succ (k : ℕ) (x y : R) :
    arcPolynomial (k + 1) x y = x ^ (k + 1) + y * arcPolynomial k x y := by
  rw [arcPolynomial, arcPolynomial, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    add_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]
  ring

lemma crossCoeff_arc_even (x₁ x₂ x₃ x₄ : R) : ∀ m,
    x₁ * arcPolynomial m x₁ x₄ - x₃ * arcPolynomial m x₂ x₃ =
      (x₁ - x₃) * powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (m + 1) +
        (x₁ * x₂ - x₃ * x₄) * crossCoeff x₁ x₂ x₃ x₄ (m + 1)
  | 0 => by simp [crossCoeff, powerSumDiffSum, arcPolynomial]
  | 1 => by
    simp [crossCoeff, powerSumDiffSum, powerSum, arcPolynomial, Finset.sum_range_succ]
    ring
  | m + 2 => by
    have h1 := crossCoeff_arc_even x₁ x₂ x₃ x₄ (m + 1)
    have h0 := crossCoeff_arc_even x₁ x₂ x₃ x₄ m
    have hp := powerSum_add_mul x₁ x₂ (m + 2)
    have a₁ := arcPolynomial_succ (m + 1) x₁ x₄
    have a₀ := arcPolynomial_succ m x₁ x₄
    have b₁ := arcPolynomial_succ (m + 1) x₂ x₃
    have b₀ := arcPolynomial_succ m x₂ x₃
    show _ = _ * powerSumDiffSum _ _ _ (m + 1 + 2) + _ * crossCoeff x₁ x₂ x₃ x₄ (m + 1 + 2)
    simp only [crossCoeff, powerSumDiffSum] at h1 h0 ⊢
    linear_combination (x₃ + x₄) * h1 - x₃ * x₄ * h0 + x₁ * a₁ - x₁ * x₃ * a₀ - x₃ * b₁ +
      x₃ * x₄ * b₀ - (x₁ - x₃) * hp

lemma crossCoeff_arc_odd (x₁ x₂ x₃ x₄ : R) : ∀ m,
    arcPolynomial m x₂ x₃ - arcPolynomial m x₁ x₄ =
      (x₁ - x₃) * powerSumDiffProd (x₃ + x₄) (x₁ * x₂) (x₃ * x₄) (m + 1) +
        (x₃ + x₄ - x₁ - x₂) * crossCoeff x₁ x₂ x₃ x₄ (m + 1)
  | 0 => by simp [crossCoeff, powerSumDiffProd, arcPolynomial]
  | 1 => by
    simp [crossCoeff, powerSumDiffProd, powerSumDiffSum, powerSum, arcPolynomial,
      Finset.sum_range_succ]
    ring
  | m + 2 => by
    have h1 := crossCoeff_arc_odd x₁ x₂ x₃ x₄ (m + 1)
    have h0 := crossCoeff_arc_odd x₁ x₂ x₃ x₄ m
    have hp := powerSum_add_mul x₁ x₂ (m + 1)
    have hd := sub_mul_powerSumDiffSum (x₁ + x₂) (x₃ + x₄) (x₁ * x₂) (m + 1)
    have a₁ := arcPolynomial_succ (m + 1) x₁ x₄
    have a₀ := arcPolynomial_succ m x₁ x₄
    have b₁ := arcPolynomial_succ (m + 1) x₂ x₃
    have b₀ := arcPolynomial_succ m x₂ x₃
    show _ = _ * powerSumDiffProd _ _ _ (m + 1 + 2) + _ * crossCoeff x₁ x₂ x₃ x₄ (m + 1 + 2)
    simp only [crossCoeff, powerSumDiffProd] at h1 h0 ⊢
    linear_combination (x₃ + x₄) * h1 - x₃ * x₄ * h0 - a₁ + x₃ * a₀ + b₁ - x₄ * b₀ +
      (x₁ - x₃) * hp + (x₁ - x₃) * hd

lemma chiZero_comm (n : ℕ) (x₁ x₂ x₃ x₄ : R) (e : Fin 2) :
    chiZero n x₁ x₂ x₃ x₄ (e + 1) * arcMatrices n x₁ x₂ x₃ x₄ e =
      wideMatrices n x₁ x₂ x₃ x₄ e * chiZero n x₁ x₂ x₃ x₄ e := by
  have hG := crossCoeff_spec x₁ x₂ x₃ x₄ n
  have hA := crossCoeff_arc_even x₁ x₂ x₃ x₄ n
  have hB := crossCoeff_arc_odd x₁ x₂ x₃ x₄ n
  fin_cases e <;>
    simp only [chiZero, arcMatrices, wideMatrices, wideEdgeFirst, wideEdgeSecond] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination hA
      | linear_combination -hA
      | linear_combination hB
      | linear_combination -hB
      | linear_combination hG
      | linear_combination hB - hG

lemma chiOne_comm (n : ℕ) (x₁ x₂ x₃ x₄ : R) (e : Fin 2) :
    chiOne n x₁ x₂ x₃ x₄ (e + 1) * wideMatrices n x₁ x₂ x₃ x₄ e =
      arcMatrices n x₁ x₂ x₃ x₄ e * chiOne n x₁ x₂ x₃ x₄ e := by
  have hG := crossCoeff_spec x₁ x₂ x₃ x₄ n
  have hA := crossCoeff_arc_even x₁ x₂ x₃ x₄ n
  have hB := crossCoeff_arc_odd x₁ x₂ x₃ x₄ n
  fin_cases e <;>
    simp only [chiOne, arcMatrices, wideMatrices, wideEdgeFirst, wideEdgeSecond] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination hA
      | linear_combination -hA
      | linear_combination hB
      | linear_combination -hB
      | linear_combination hG
      | linear_combination hB - hG
      | linear_combination hG - hB
      | linear_combination -hG

lemma chiOne_mul_chiZero (n : ℕ) (x₁ x₂ x₃ x₄ : R) (e : Fin 2) :
    chiOne n x₁ x₂ x₃ x₄ e * chiZero n x₁ x₂ x₃ x₄ e = (x₁ - x₃) • 1 ∧
      chiZero n x₁ x₂ x₃ x₄ e * chiOne n x₁ x₂ x₃ x₄ e = (x₁ - x₃) • 1 := by
  constructor <;> fin_cases e <;> simp only [chiOne, chiZero] <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

section Naturality

variable {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (φ : F)

lemma map_powerSum (s p : R) : ∀ m, φ (powerSum s p m) = powerSum (φ s) (φ p) m
  | 0 => by simp [powerSum, map_ofNat]
  | 1 => by simp [powerSum]
  | m + 2 => by simp [powerSum, map_powerSum s p (m + 1), map_powerSum s p m]

lemma map_powerSumDiffSum (s t p : R) :
    ∀ m, φ (powerSumDiffSum s t p m) = powerSumDiffSum (φ s) (φ t) (φ p) m
  | 0 => by simp [powerSumDiffSum]
  | 1 => by simp [powerSumDiffSum]
  | m + 2 => by
    simp [powerSumDiffSum, map_powerSum, map_powerSumDiffSum s t p (m + 1),
      map_powerSumDiffSum s t p m]

lemma map_powerSumDiffProd (t p q : R) :
    ∀ m, φ (powerSumDiffProd t p q m) = powerSumDiffProd (φ t) (φ p) (φ q) m
  | 0 => by simp [powerSumDiffProd]
  | 1 => by simp [powerSumDiffProd]
  | m + 2 => by
    simp [powerSumDiffProd, map_powerSum, map_powerSumDiffProd t p q (m + 1),
      map_powerSumDiffProd t p q m]

lemma map_crossCoeff (x₁ x₂ x₃ x₄ : R) :
    ∀ m, φ (crossCoeff x₁ x₂ x₃ x₄ m) = crossCoeff (φ x₁) (φ x₂) (φ x₃) (φ x₄) m
  | 0 => by simp [crossCoeff]
  | 1 => by simp [crossCoeff]
  | m + 2 => by
    simp [crossCoeff, map_powerSumDiffSum, map_crossCoeff x₁ x₂ x₃ x₄ (m + 1),
      map_crossCoeff x₁ x₂ x₃ x₄ m]

lemma map_arcPolynomial (n : ℕ) (x y : R) :
    φ (arcPolynomial n x y) = arcPolynomial n (φ x) (φ y) := by
  simp [arcPolynomial]

end Naturality

end Canon.LinkHomology.KhovanovRozansky
