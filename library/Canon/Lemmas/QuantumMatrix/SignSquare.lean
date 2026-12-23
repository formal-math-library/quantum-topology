/-
The value of the sign functional on the sign vector, and the scalar of the determinant zigzag.
-/
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Canon.Lemmas.QuantumMatrix.Transpose

/-!
# The sign functional on the sign vector

Let `q` be a unit of a commutative ring `R` and `t = q⁻¹ ^ 2`.

* `QuantumGroup.sum_perm_pow_inversions`: the generating function of the number of inversions
  of the permutations of `n` letters is `∏ i < n, (1 + t + ⋯ + t ^ i)`.
* `QuantumGroup.FRT.signFn_signVec_eq_prod`: the value of the sign functional on the sign vector
  of the words of length `n` in `n` letters is this product, and it does not vanish in a domain
  when `t ^ j ≠ 1` for `0 < j ≤ n` (`QuantumGroup.FRT.signFn_signVec_ne_zero`).
* `QuantumGroup.FRT.sum_signCoeff_cons_mul_signCoeff_snoc`: the sum over the words `r` of length
  `m` in `m + 1` letters of the product of the sign coefficients of the word `r` with the last
  letter put in front and of the word `r` with the last letter put at the end is
  `(-q⁻¹) ^ m * ∏ i < m, (1 + t + ⋯ + t ^ i)`.
-/

namespace QuantumGroup

open Finset

section Mahonian

variable {R : Type*} [CommRing R]

/-- The generating function of the number of inversions of the permutations of `n` letters:
`∑ σ, t ^ ℓ(σ) = ∏ i < n, (1 + t + ⋯ + t ^ i)`. -/
theorem sum_perm_pow_inversions (t : R) : ∀ n : ℕ,
    ∑ σ : Equiv.Perm (Fin n), t ^ inversions σ = ∏ i ∈ range n, ∑ j ∈ range (i + 1), t ^ j
  | 0 => by simp [inversions]
  | n + 1 => by
    rw [← (Equiv.ofBijective _ permSucc_bijective).sum_comp, Fintype.sum_prod_type,
      prod_range_succ, ← sum_perm_pow_inversions t n, mul_comm,
      ← Fin.sum_univ_eq_sum_range (fun j => t ^ j) (n + 1), Finset.sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun τ _ => ?_
    simp only [Equiv.ofBijective_apply, inversions_permSucc, pow_add]

/-- In a domain the product `∏ i < n, (1 + t + ⋯ + t ^ i)` does not vanish when `t ^ j ≠ 1` for
`0 < j ≤ n`. -/
theorem prod_geom_sum_ne_zero [IsDomain R] {t : R} {n : ℕ}
    (h : ∀ j, 0 < j → j ≤ n → t ^ j ≠ 1) :
    ∏ i ∈ range n, ∑ j ∈ range (i + 1), t ^ j ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro i hi h0
  have h1 := geom_sum_mul t (i + 1)
  rw [h0, zero_mul] at h1
  exact h (i + 1) (Nat.succ_pos i) (mem_range.1 hi) (sub_eq_zero.1 h1.symm)

/-- A sequence of `m` letters among the first `m` of `m + 1` letters, followed by the last
letter, has the inversions of the sequence. -/
theorem inversions_snoc_castSucc {m : ℕ} (τ : Fin m → Fin m) :
    inversions (Fin.snoc (fun i => (τ i).castSucc) (Fin.last m) : Fin (m + 1) → Fin (m + 1)) =
      inversions τ := by
  unfold inversions
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_castSucc]
  have h0 : ∀ b : Fin (m + 1), ¬(Fin.last m < b ∧
      (Fin.snoc (fun i => (τ i).castSucc) (Fin.last m) : Fin (m + 1) → Fin (m + 1)) b <
        (Fin.snoc (fun i => (τ i).castSucc) (Fin.last m) : Fin (m + 1) → Fin (m + 1))
          (Fin.last m)) :=
    fun b h => absurd h.1 (not_lt.2 (Fin.le_last b))
  rw [Finset.sum_eq_zero (s := univ) (f := fun b : Fin (m + 1) => if Fin.last m < b ∧
      (Fin.snoc (fun i => (τ i).castSucc) (Fin.last m) : Fin (m + 1) → Fin (m + 1)) b <
        (Fin.snoc (fun i => (τ i).castSucc) (Fin.last m) : Fin (m + 1) → Fin (m + 1))
          (Fin.last m) then 1 else 0) fun b _ => if_neg (h0 b), add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_castSucc, if_neg, add_zero]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
  · rintro ⟨-, h⟩
    rw [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h (not_lt.2 (Fin.le_last _))

end Mahonian

namespace FRT

section SignSquare

variable {R : Type*} [CommRing R]

/-- The value of the sign functional on the sign vector of the words of length `n` in `n`
letters: `∏ i < n, (1 + t + ⋯ + t ^ i)` with `t = q⁻¹ ^ 2`. -/
theorem signFn_signVec_eq_prod (q : Rˣ) (n : ℕ) :
    signFn q n (signVec q n) =
      ∏ i ∈ range n, ∑ j ∈ range (i + 1), ((↑q⁻¹ : R) ^ 2) ^ j := by
  rw [signFn_signVec, ← sum_perm_pow_inversions,
    ← sum_perm_eq_sum_fun (fun w : Fin n → Fin n => signCoeff q w ^ 2) fun w hw => by
      rw [signCoeff_of_not_injective q hw, zero_pow two_ne_zero]]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signCoeff_perm, ← pow_mul, mul_comm, pow_mul, neg_sq]

/-- In a domain the value of the sign functional on the sign vector of the words of length `n`
does not vanish when `(q⁻¹ ^ 2) ^ j ≠ 1` for `0 < j ≤ n`. -/
theorem signFn_signVec_ne_zero [IsDomain R] (q : Rˣ) {n : ℕ}
    (h : ∀ j, 0 < j → j ≤ n → ((↑q⁻¹ : R) ^ 2) ^ j ≠ 1) :
    signFn q n (signVec q n) ≠ 0 := by
  rw [signFn_signVec_eq_prod]
  exact prod_geom_sum_ne_zero h

/-- A word of length `m` in `m + 1` letters that, with the last letter put in front, has no
repeated letter is a permutation of the first `m` letters. -/
theorem exists_perm_of_injective_cons_last {m : ℕ} {r : Fin m → Fin (m + 1)}
    (hr : Function.Injective (Fin.cons (Fin.last m) r : Fin (m + 1) → Fin (m + 1))) :
    ∃ τ : Equiv.Perm (Fin m), (fun i => (τ i).castSucc) = r := by
  have hne : ∀ i, r i ≠ Fin.last m := fun i h => by
    have h2 : (Fin.cons (Fin.last m) r : Fin (m + 1) → Fin (m + 1)) i.succ =
        (Fin.cons (Fin.last m) r : Fin (m + 1) → Fin (m + 1)) 0 := by
      rw [Fin.cons_succ, Fin.cons_zero, h]
    exact Fin.succ_ne_zero i (hr h2)
  have hinj : Function.Injective fun i => (r i).castPred (hne i) := fun i i' h => by
    have h1 : r i = r i' := by
      have := congrArg Fin.castSucc h
      simpa using this
    have h2 : (Fin.cons (Fin.last m) r : Fin (m + 1) → Fin (m + 1)) i.succ =
        (Fin.cons (Fin.last m) r : Fin (m + 1) → Fin (m + 1)) i'.succ := by
      rw [Fin.cons_succ, Fin.cons_succ, h1]
    exact Fin.succ_injective _ (hr h2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_⟩
  funext i
  simp

/-- The word of a permutation of the first `m` of `m + 1` letters with the last letter put in
front is the word of a permutation. -/
theorem cons_last_castSucc_eq_permSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (Fin.cons (Fin.last m) (fun i => (τ i).castSucc) : Fin (m + 1) → Fin (m + 1)) =
      permSucc (Fin.last m) τ := by
  funext i
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero, permSucc_zero]
  | succ j => rw [Fin.cons_succ, permSucc_succ, Fin.succAbove_last]

/-- The word of a permutation of the first `m` of `m + 1` letters followed by the last letter
has no repeated letter. -/
theorem injective_snoc_castSucc_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Function.Injective
      (Fin.snoc (fun i => (τ i).castSucc) (Fin.last m) : Fin (m + 1) → Fin (m + 1)) := by
  intro a b h
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (Fin.castSucc_lt_last _).ne
  | cast a =>
    induction b using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (Fin.castSucc_lt_last _).ne
    | cast b =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      rw [τ.injective (Fin.castSucc_injective _ h)]

/-- The scalar of the determinant zigzag: the sum over the words `r` of length `m` in `m + 1`
letters of the product of the sign coefficients of `r` with the last letter put in front and
of `r` followed by the last letter is `(-q⁻¹) ^ m * ∏ i < m, (1 + t + ⋯ + t ^ i)` with
`t = q⁻¹ ^ 2`. -/
theorem sum_signCoeff_cons_mul_signCoeff_snoc (q : Rˣ) (m : ℕ) :
    ∑ r : Fin m → Fin (m + 1),
        signCoeff q (Fin.cons (Fin.last m) r : Fin (m + 1) → Fin (m + 1)) *
          signCoeff q (Fin.snoc r (Fin.last m) : Fin (m + 1) → Fin (m + 1)) =
      (-(↑q⁻¹ : R)) ^ m * ∏ i ∈ range m, ∑ j ∈ range (i + 1), ((↑q⁻¹ : R) ^ 2) ^ j := by
  rw [← sum_perm_pow_inversions, Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (fun (τ : Equiv.Perm (Fin m)) (i : Fin m) => (τ i).castSucc)
    (fun τ τ' h => Equiv.ext fun i => Fin.castSucc_injective _ (congrFun h i)) _ _
    (fun r hr => ?_) fun τ => ?_
  · rw [signCoeff_of_not_injective q fun h => hr (exists_perm_of_injective_cons_last h),
      zero_mul]
  · rw [cons_last_castSucc_eq_permSucc, signCoeff_perm, inversions_permSucc, Fin.val_last,
      signCoeff_of_injective q (injective_snoc_castSucc_last τ), inversions_snoc_castSucc,
      pow_add, mul_assoc, ← pow_two, ← pow_mul (-(↑q⁻¹ : R)), mul_comm (inversions _) 2,
      pow_mul (-(↑q⁻¹ : R)), neg_sq]

end SignSquare

end FRT

end QuantumGroup
