/-
The leading term of a product of powers of a monic polynomial evaluated at elements of an algebra.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic

/-!
# Leading terms of products of monic polynomials

Let `T` be a monic polynomial of degree `N` over a commutative ring `R` and `x 0, …, x (n - 1)`
elements of an `R`-algebra.  The ordered product of the powers `T (x i) ^ k i` is the ordered
product of the powers `x i ^ (N * k i)` plus a combination of ordered products `∏ x i ^ j i`
with `j i ≤ N * k i` for all `i` and `∑ j i < N * ∑ k i`.

The products are taken in the order of the indices, as products of lists, and no commutation
between the `x i` is needed.

## Main results

* `Polynomial.aeval_pow_sub_pow_mem_span`: the case of one element.
* `Polynomial.prod_ofFn_aeval_pow_sub_mem_span`: the leading term of the product.
-/

open Polynomial

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K]

/-- The product of a combination of elements of `L` and a combination of elements of `U` lies in
a submodule that contains all the products of an element of `L` and an element of `U`. -/
theorem Submodule.mul_mem_of_mem_span_of_forall_mul_mem {L U : Set K} {W : Submodule R K}
    (h : ∀ a ∈ L, ∀ b ∈ U, a * b ∈ W) {l u : K} (hl : l ∈ Submodule.span R L)
    (hu : u ∈ Submodule.span R U) : l * u ∈ W := by
  have hle : Submodule.span R L * Submodule.span R U ≤ W := by
    rw [Submodule.span_mul_span]
    exact Submodule.span_le.2 (Set.mul_subset_iff.2 h)
  exact hle (Submodule.mul_mem_mul hl hu)

namespace Polynomial

/-- For a monic polynomial `T` of degree `N`, the power `T (x) ^ k` is `x ^ (N * k)` plus a
combination of the powers `x ^ j` with `j < N * k`. -/
theorem aeval_pow_sub_pow_mem_span {T : R[X]} (hT : T.Monic) (x : K) (k : ℕ) :
    aeval x T ^ k - x ^ (T.natDegree * k) ∈
      Submodule.span R {y | ∃ j, j < T.natDegree * k ∧ y = x ^ j} := by
  have h1 := congrArg (aeval x) (hT.pow k).as_sum
  rw [hT.natDegree_pow, mul_comm k, map_add, map_sum, map_pow, map_pow, aeval_X] at h1
  rw [h1, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

/-- A power of the first element times an ordered product of powers of the others is an ordered
product of powers of all the elements. -/
theorem pow_mul_prod_ofFn_mem {n : ℕ} (x : Fin (n + 1) → K) (k : Fin (n + 1) → ℕ) (N : ℕ)
    {j₀ : ℕ} {j' : Fin n → ℕ} (h₀ : j₀ ≤ N * k 0) (h' : ∀ i, j' i ≤ N * k i.succ)
    (hlt : j₀ + ∑ i, j' i < N * ∑ i, k i) :
    x 0 ^ j₀ * (List.ofFn fun i : Fin n => x i.succ ^ j' i).prod ∈
      {y | ∃ j : Fin (n + 1) → ℕ, (∀ i, j i ≤ N * k i) ∧ ∑ i, j i < N * ∑ i, k i ∧
        y = (List.ofFn fun i => x i ^ j i).prod} := by
  refine ⟨Fin.cons j₀ j', fun i => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · rwa [Fin.cons_zero]
    · rw [Fin.cons_succ]
      exact h' i
  · rw [Fin.sum_univ_succ (Fin.cons j₀ j' : Fin (n + 1) → ℕ), Fin.cons_zero]
    simp only [Fin.cons_succ]
    exact hlt
  · rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- **The leading term of a product of powers of a monic polynomial.**  Let `T` be a monic
polynomial of degree `N` over `R` and `x i` elements of an `R`-algebra.  The ordered product of
the powers `T (x i) ^ k i` differs from the ordered product of the powers `x i ^ (N * k i)` by a
combination of ordered products `∏ x i ^ j i` with `j i ≤ N * k i` for all `i` and
`∑ j i < N * ∑ k i`. -/
theorem prod_ofFn_aeval_pow_sub_mem_span {T : R[X]} (hT : T.Monic) :
    ∀ {n : ℕ} (x : Fin n → K) (k : Fin n → ℕ),
      (List.ofFn fun i => aeval (x i) T ^ k i).prod -
          (List.ofFn fun i => x i ^ (T.natDegree * k i)).prod ∈
        Submodule.span R {y | ∃ j : Fin n → ℕ, (∀ i, j i ≤ T.natDegree * k i) ∧
          ∑ i, j i < T.natDegree * ∑ i, k i ∧ y = (List.ofFn fun i => x i ^ j i).prod}
  | 0, x, k => by simp
  | n + 1, x, k => by
    have ih := prod_ofFn_aeval_pow_sub_mem_span hT (fun i : Fin n => x i.succ) fun i => k i.succ
    have h0 := aeval_pow_sub_pow_mem_span hT (x 0) (k 0)
    have hsum : ∑ i, k i = k 0 + ∑ i : Fin n, k i.succ := Fin.sum_univ_succ k
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have e : ∀ p q a b : K, p * q - a * b = a * (q - b) + (p - a) * b + (p - a) * (q - b) :=
      fun p q a b => by
        rw [mul_sub, sub_mul, sub_mul, mul_sub, mul_sub]
        abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.mul_mem_of_mem_span_of_forall_mul_mem ?_ (Submodule.subset_span (Set.mem_singleton _)) ih
      rintro _ rfl _ ⟨j', hj', hlt, rfl⟩
      refine Submodule.subset_span (pow_mul_prod_ofFn_mem x k _ le_rfl hj' ?_)
      rw [hsum, mul_add]
      exact Nat.add_lt_add_left hlt _
    · refine Submodule.mul_mem_of_mem_span_of_forall_mul_mem ?_ h0 (Submodule.subset_span (Set.mem_singleton _))
      rintro _ ⟨j₀, hj₀, rfl⟩ _ rfl
      refine Submodule.subset_span (pow_mul_prod_ofFn_mem x k _ hj₀.le (fun i => le_rfl) ?_)
      rw [hsum, mul_add, ← Finset.mul_sum]
      exact Nat.add_lt_add_right hj₀ _
    · refine Submodule.mul_mem_of_mem_span_of_forall_mul_mem ?_ h0 ih
      rintro _ ⟨j₀, hj₀, rfl⟩ _ ⟨j', hj', hlt, rfl⟩
      refine Submodule.subset_span (pow_mul_prod_ofFn_mem x k _ hj₀.le hj' ?_)
      rw [hsum, mul_add]
      exact Nat.add_lt_add hj₀ hlt

end Polynomial
