import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

universe u₁ u₂ u₃

open Module

namespace EulerCharModels

variable {K : Type*} [Field K]
  {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
  [∀ k, AddCommGroup (A k)] [∀ k, Module K (A k)]
  [∀ k, AddCommGroup (B k)] [∀ k, Module K (B k)]
  [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
  {i : ∀ k, A k →ₗ[K] B k} {p : ∀ k, B k →ₗ[K] C k} {δ : ∀ k, C (k + 1) →ₗ[K] A k}

variable (i p δ) in
structure LongExact : Prop where
  exact_i_p : ∀ k, Function.Exact (i k) (p k)
  exact_p_δ : ∀ k, Function.Exact (p (k + 1)) (δ k)
  exact_δ_i : ∀ k, Function.Exact (δ k) (i k)
  surjective_p_zero : Function.Surjective (p 0)

namespace LongExact

variable (h : LongExact i p δ)
include h

theorem finrank_A [∀ k, Module.Finite K (A k)] (k : ℕ) :
    finrank K (A k) = finrank K (LinearMap.range (δ k)) + finrank K (LinearMap.range (i k)) := by
  have e := LinearMap.finrank_range_add_finrank_ker (i k)
  rw [LinearMap.exact_iff.1 (h.exact_δ_i k)] at e
  omega

theorem finrank_B [∀ k, Module.Finite K (B k)] (k : ℕ) :
    finrank K (B k) = finrank K (LinearMap.range (i k)) + finrank K (LinearMap.range (p k)) := by
  have e := LinearMap.finrank_range_add_finrank_ker (p k)
  rw [LinearMap.exact_iff.1 (h.exact_i_p k)] at e
  omega

theorem finrank_C_zero : finrank K (C 0) = finrank K (LinearMap.range (p 0)) := by
  rw [LinearMap.range_eq_top.2 h.surjective_p_zero, finrank_top]

theorem finrank_C_succ [∀ k, Module.Finite K (C k)] (k : ℕ) :
    finrank K (C (k + 1)) =
      finrank K (LinearMap.range (δ k)) + finrank K (LinearMap.range (p (k + 1))) := by
  have e := LinearMap.finrank_range_add_finrank_ker (δ k)
  rw [LinearMap.exact_iff.1 (h.exact_p_δ k)] at e
  omega

theorem sum_range_succ_eq [∀ k, Module.Finite K (A k)] [∀ k, Module.Finite K (B k)]
    [∀ k, Module.Finite K (C k)] (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k *
        ((finrank K (A k) : ℤ) - finrank K (B k) + finrank K (C k)) =
      (-1) ^ m * (finrank K (LinearMap.range (δ m)) : ℤ) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, h.finrank_A, h.finrank_B, h.finrank_C_zero]
    push_cast
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, h.finrank_A, h.finrank_B, h.finrank_C_succ]
    push_cast
    ring

theorem alternatingSum_finrank_eq_zero [∀ k, Module.Finite K (A k)]
    [∀ k, Module.Finite K (B k)] [∀ k, Module.Finite K (C k)] (n : ℕ)
    (hC : ∀ k, n ≤ k → finrank K (C k) = 0) :
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k *
        ((finrank K (A k) : ℤ) - finrank K (B k) + finrank K (C k)) = 0 := by
  cases n with
  | zero => rw [Finset.sum_range_zero]
  | succ m =>
    have hδ : finrank K (LinearMap.range (δ m)) = 0 := by
      have e := h.finrank_C_succ m
      rw [hC (m + 1) le_rfl] at e
      omega
    rw [h.sum_range_succ_eq m, hδ, Nat.cast_zero, mul_zero]

theorem module_finite_C [∀ k, Module.Finite K (A k)] [∀ k, Module.Finite K (B k)] (k : ℕ) :
    Module.Finite K (C k) := by
  cases k with
  | zero => exact Module.Finite.of_surjective (p 0) h.surjective_p_zero
  | succ k =>
    have hex : Function.Exact (p (k + 1)) (δ k).rangeRestrict := by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
      exact LinearMap.exact_iff.1 (h.exact_p_δ k)
    exact Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict (δ k))

theorem finrank_C_eq_zero [∀ k, Module.Finite K (A k)] [∀ k, Module.Finite K (B k)] {n : ℕ}
    (hA : ∀ k, n ≤ k → finrank K (A k) = 0) (hB : ∀ k, n ≤ k → finrank K (B k) = 0)
    (k : ℕ) (hk : n + 1 ≤ k) : finrank K (C k) = 0 := by
  have : ∀ k, Module.Finite K (C k) := h.module_finite_C
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e := h.finrank_C_succ j
  have e₁ := Submodule.finrank_le (LinearMap.range (δ j))
  have e₂ := LinearMap.finrank_range_le (p (j + 1))
  have e₃ := hA j (by omega)
  have e₄ := hB (j + 1) (by omega)
  omega

theorem alternatingSum_finrank_eq_zero_of_finite [∀ k, Module.Finite K (A k)]
    [∀ k, Module.Finite K (B k)] (n : ℕ) (hA : ∀ k, n ≤ k → finrank K (A k) = 0)
    (hB : ∀ k, n ≤ k → finrank K (B k) = 0) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((finrank K (A k) : ℤ) - finrank K (B k) + finrank K (C k)) = 0 := by
  have : ∀ k, Module.Finite K (C k) := h.module_finite_C
  exact h.alternatingSum_finrank_eq_zero (n + 1) (h.finrank_C_eq_zero hA hB)

theorem sum_C_add_sum_A [∀ k, Module.Finite K (A k)] [∀ k, Module.Finite K (B k)] (n : ℕ)
    (hA : ∀ k, n ≤ k → finrank K (A k) = 0) (hB : ∀ k, n ≤ k → finrank K (B k) = 0) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (finrank K (C k) : ℤ) +
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (finrank K (A k) : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (finrank K (B k) : ℤ) := by
  rw [← sub_eq_zero, ← h.alternatingSum_finrank_eq_zero_of_finite n hA hB,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end LongExact

end EulerCharModels
