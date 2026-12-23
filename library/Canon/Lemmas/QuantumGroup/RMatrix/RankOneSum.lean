/-
Chosen sums of families indexed by one position, and their images in the vector representation of
rank one.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues

/-!
# Sums along a one-letter word in the vector representation

The terms of a sum over the families `n` of natural numbers on the positions of a one-letter
word are indexed by one natural number.  In the vector representation of rank one, where
`E² = 0`, only the terms of the indices `0` and `1` survive.  This file evaluates such sums with
arbitrary scalar coefficients, without assuming that they converge: the chosen sum `Hadic.tsum`
is `0` for a family without a sum.

## Main results

* `Hadic.map_tsum_fin_one`: the image of the chosen sum of a family indexed by `Fin 1 → ℕ` under
  a linear map that kills all but the first `N` members.
* `QuantumGroup.UhB.posRootVector_singleton`, `QuantumGroup.UhB.negRootVector_singleton`: the
  root vectors of a one-letter word are the generators.
* `QuantumGroup.UhB.map_tsum_tmul_singleton`, `QuantumGroup.UhB.map_tsum_tmul_singleton_swap`:
  the images `a₀ b₀ + a₁ b₁ • F ⊗ E` and `a₀ b₀ + a₁ b₁ • E ⊗ F` of the sums of the families
  `a_n • F^{(n)} ⊗̂ b_n • E^n` and `b_n • E^n ⊗̂ a_n • F^{(n)}`.
-/

open PowerSeries Kronecker

namespace Hadic

variable (k : Type*) [CommRing k] {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [AddCommGroup W] [Module k⟦X⟧ W]
  [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W]

/-- The image under a linear map `f` of the chosen sum of a family `x` indexed by the families
of natural numbers on one position, when `f` kills `x n` for `n 0 ≥ N`: it is the sum of the
images of the first `N` members, or else the family has no sum and its chosen sum is `0`. -/
theorem map_tsum_fin_one (f : V →ₗ[k⟦X⟧] W) (x : (Fin 1 → ℕ) → V) (N : ℕ)
    (h : ∀ n, N ≤ n 0 → f (x n) = 0) :
    f (tsum k x) = ∑ m ∈ Finset.range N, f (x fun _ => m) ∨ tsum k x = 0 := by
  by_cases hs : ∃ s, HasSum k x s
  · obtain ⟨s, hs⟩ := hs
    left
    rw [tsum_eq_of_hasSum k hs]
    exact (hs.comp_equiv k (Equiv.funUnique (Fin 1) ℕ).symm).map_eq_sum_range k f N
      fun m hm => h _ hm
  · right
    exact tsum_eq_zero_of_forall_not_hasSum k fun s hs' => hs ⟨s, hs'⟩

end Hadic

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

variable (k C t) in
/-- The only root vector `E_r` of a one-letter word is the generator `E`. -/
theorem posRootVector_singleton (i : I) (r : Fin [i].length) :
    posRootVector k C t [i] r = E k C t i := by
  obtain ⟨r, hr⟩ := r
  obtain rfl : r = 0 := by simpa using hr
  exact rootVectorE_cons_zero _ _ _ _ _ _ i []

variable (k C t) in
/-- The only root vector `F_r` of a one-letter word is the generator `F`. -/
theorem negRootVector_singleton (i : I) (r : Fin [i].length) :
    negRootVector k C t [i] r = F k C t i := by
  obtain ⟨r, hr⟩ := r
  obtain rfl : r = 0 := by simpa using hr
  exact rootVectorF_cons_zero _ _ _ _ _ _ i []

variable (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- Along a one-letter word, the chosen sum of the family
`a_n • F^{(n)} ⊗̂ b_n • E^n`, with arbitrary scalars `a_n` and `b_n`, has the image
`a₀ b₀ + a₁ b₁ • F ⊗ E` in the tensor square of the vector representation, or else the family
has no sum and the chosen sum is `0`. -/
theorem map_tsum_tmul_singleton (i : I) (a b : Fin [i].length → ℕ → k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ x y, Φ (Hadic.tmul k x y) = ρ x ⊗ₖ ρ y) :
    Φ (Hadic.tsum k fun n : Fin [i].length → ℕ =>
        Hadic.tmul k
          (List.ofFn fun r : Fin [i].length =>
            a r (n r) • dividedPowerB (q k t ^ C.d ([i].get r)) (negRootVector k C t [i] r)
              (n r)).reverse.prod
          (List.ofFn fun r : Fin [i].length =>
            b r (n r) • posRootVector k C t [i] r ^ n r).reverse.prod) =
        (a 0 0 * b 0 0) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧) +
          (a 0 1 * b 0 1) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ∨
      (Hadic.tsum k fun n : Fin [i].length → ℕ =>
        Hadic.tmul k
          (List.ofFn fun r : Fin [i].length =>
            a r (n r) • dividedPowerB (q k t ^ C.d ([i].get r)) (negRootVector k C t [i] r)
              (n r)).reverse.prod
          (List.ofFn fun r : Fin [i].length =>
            b r (n r) • posRootVector k C t [i] r ^ n r).reverse.prod) = 0 := by
  have hE2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pow_two]
  have hterm : ∀ n : Fin [i].length → ℕ,
      Φ.toLinearMap (Hadic.tmul k
        (List.ofFn fun r : Fin [i].length =>
          a r (n r) • dividedPowerB (q k t ^ C.d ([i].get r)) (negRootVector k C t [i] r)
            (n r)).reverse.prod
        (List.ofFn fun r : Fin [i].length =>
          b r (n r) • posRootVector k C t [i] r ^ n r).reverse.prod) =
        (a 0 (n 0) * b 0 (n 0)) •
          (ρ (dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0)) ⊗ₖ
            ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ n 0)) := by
    intro n
    simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.prod_singleton, posRootVector_singleton,
      negRootVector_singleton, AlgHom.toLinearMap_apply, hΦ, map_smul, map_pow, hE,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rw [mul_comm]
    rfl
  rcases Hadic.map_tsum_fin_one k Φ.toLinearMap _ 2 (fun n hn => by
      rw [hterm n, pow_eq_zero_of_le hn hE2, Matrix.kronecker_zero, smul_zero]) with h | h
  · left
    rw [AlgHom.toLinearMap_apply] at h
    refine h.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one, hterm, hterm]
    simp [dividedPower_zero, dividedPower_one, hF]
  · right
    exact h

/-- Along a one-letter word, the chosen sum of the family
`b_n • E^n ⊗̂ a_n • F^{(n)}`, with arbitrary scalars `a_n` and `b_n`, has the image
`a₀ b₀ + a₁ b₁ • E ⊗ F` in the tensor square of the vector representation, or else the family
has no sum and the chosen sum is `0`. -/
theorem map_tsum_tmul_singleton_swap (i : I) (a b : Fin [i].length → ℕ → k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ x y, Φ (Hadic.tmul k x y) = ρ x ⊗ₖ ρ y) :
    Φ (Hadic.tsum k fun n : Fin [i].length → ℕ =>
        Hadic.tmul k
          (List.ofFn fun r : Fin [i].length =>
            b r (n r) • posRootVector k C t [i] r ^ n r).reverse.prod
          (List.ofFn fun r : Fin [i].length =>
            a r (n r) • dividedPowerB (q k t ^ C.d ([i].get r)) (negRootVector k C t [i] r)
              (n r)).reverse.prod) =
        (a 0 0 * b 0 0) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧) +
          (a 0 1 * b 0 1) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ∨
      (Hadic.tsum k fun n : Fin [i].length → ℕ =>
        Hadic.tmul k
          (List.ofFn fun r : Fin [i].length =>
            b r (n r) • posRootVector k C t [i] r ^ n r).reverse.prod
          (List.ofFn fun r : Fin [i].length =>
            a r (n r) • dividedPowerB (q k t ^ C.d ([i].get r)) (negRootVector k C t [i] r)
              (n r)).reverse.prod) = 0 := by
  have hE2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pow_two]
  have hterm : ∀ n : Fin [i].length → ℕ,
      Φ.toLinearMap (Hadic.tmul k
        (List.ofFn fun r : Fin [i].length =>
          b r (n r) • posRootVector k C t [i] r ^ n r).reverse.prod
        (List.ofFn fun r : Fin [i].length =>
          a r (n r) • dividedPowerB (q k t ^ C.d ([i].get r)) (negRootVector k C t [i] r)
            (n r)).reverse.prod) =
        (a 0 (n 0) * b 0 (n 0)) •
          (((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ n 0) ⊗ₖ
            ρ (dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0))) := by
    intro n
    simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.prod_singleton, posRootVector_singleton,
      negRootVector_singleton, AlgHom.toLinearMap_apply, hΦ, map_smul, map_pow, hE,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rfl
  rcases Hadic.map_tsum_fin_one k Φ.toLinearMap _ 2 (fun n hn => by
      rw [hterm n, pow_eq_zero_of_le hn hE2, Matrix.zero_kronecker, smul_zero]) with h | h
  · left
    rw [AlgHom.toLinearMap_apply] at h
    refine h.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one, hterm, hterm]
    simp [dividedPower_zero, dividedPower_one, hF]
  · right
    exact h

end UhB

end QuantumGroup
