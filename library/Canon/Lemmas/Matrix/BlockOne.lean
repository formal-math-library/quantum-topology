/-
Block matrices `diag(A, 1)`.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Real.Basic

/-!
# The block matrices `diag(A, 1)`

For `m ≤ n`, a square matrix `A` of size `m` gives the square matrix `diag(A, 1)` of size `n`,
with `A` in the first `m` rows and columns and the identity elsewhere. This file defines this
map, `Matrix.blockOne`, a homomorphism of monoids, and shows that it is compatible with
composition, transposition and determinants, and preserves orthogonal matrices.
-/

namespace Matrix

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- The splitting of the indices below `n` into those below `m` and the others, for `m ≤ n`. -/
def blockOneEquiv (h : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))

/-- The equivalence `blockOneEquiv h` sends an index `a` of the first summand to the index `a`. -/
theorem blockOneEquiv_inl (h : m ≤ n) (a : Fin m) : (blockOneEquiv h (Sum.inl a) : ℕ) = a := by
  simp [blockOneEquiv]

/-- The equivalence `blockOneEquiv h` sends an index `b` of the second summand to the index `m + b`.
-/
theorem blockOneEquiv_inr (h : m ≤ n) (b : Fin (n - m)) :
    (blockOneEquiv h (Sum.inr b) : ℕ) = m + b := by
  simp [blockOneEquiv]

/-- The block matrix `diag(A, 1)` of size `n` made from a matrix `A` of size `m ≤ n`. -/
def blockOne (h : m ≤ n) : Matrix (Fin m) (Fin m) R →* Matrix (Fin n) (Fin n) R where
  toFun A := reindex (blockOneEquiv h) (blockOneEquiv h) (fromBlocks A 0 0 1)
  map_one' := by
    rw [fromBlocks_one, reindex_apply, submatrix_one_equiv]
  map_mul' A B := by
    rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    simp

/-- The entries of `diag(A, 1)`. -/
theorem blockOne_apply (h : m ≤ n) (A : Matrix (Fin m) (Fin m) R) (i j : Fin n) :
    blockOne h A i j =
      if hij : (i : ℕ) < m ∧ (j : ℕ) < m then A ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else if i = j then 1 else 0 := by
  obtain ⟨x, rfl⟩ := (blockOneEquiv h).surjective i
  obtain ⟨y, rfl⟩ := (blockOneEquiv h).surjective j
  change fromBlocks A 0 0 1 ((blockOneEquiv h).symm (blockOneEquiv h x))
    ((blockOneEquiv h).symm (blockOneEquiv h y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | b <;> rcases y with c | d
  · rw [fromBlocks_apply₁₁, dif_pos ⟨by rw [blockOneEquiv_inl]; exact a.2,
      by rw [blockOneEquiv_inl]; exact c.2⟩]
    congr 1
  · rw [fromBlocks_apply₁₂, dif_neg (fun hh => by
      have := hh.2
      rw [blockOneEquiv_inr] at this
      omega), if_neg (fun hh => by
      have := congrArg Fin.val hh
      rw [blockOneEquiv_inl, blockOneEquiv_inr] at this
      have := a.2
      omega)]
    rfl
  · rw [fromBlocks_apply₂₁, dif_neg (fun hh => by
      have := hh.1
      rw [blockOneEquiv_inr] at this
      omega), if_neg (fun hh => by
      have := congrArg Fin.val hh
      rw [blockOneEquiv_inl, blockOneEquiv_inr] at this
      have := c.2
      omega)]
    rfl
  · rw [fromBlocks_apply₂₂, dif_neg (fun hh => by
      have := hh.1
      rw [blockOneEquiv_inr] at this
      omega), one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]

/-- For `m = n` nothing is added. -/
theorem blockOne_self (A : Matrix (Fin m) (Fin m) R) : blockOne (le_refl m) A = A := by
  ext i j
  rw [blockOne_apply, dif_pos ⟨i.2, j.2⟩]

/-- Adding ones in two steps is adding them in one step. -/
theorem blockOne_blockOne (h₁ : m ≤ n) (h₂ : n ≤ k) (A : Matrix (Fin m) (Fin m) R) :
    blockOne h₂ (blockOne h₁ A) = blockOne (h₁.trans h₂) A := by
  ext i j
  rw [blockOne_apply, blockOne_apply]
  by_cases hm : (i : ℕ) < m ∧ (j : ℕ) < m
  · rw [dif_pos ⟨lt_of_lt_of_le hm.1 h₁, lt_of_lt_of_le hm.2 h₁⟩, blockOne_apply, dif_pos hm,
      dif_pos hm]
  · rw [dif_neg hm]
    by_cases hn : (i : ℕ) < n ∧ (j : ℕ) < n
    · rw [dif_pos hn, blockOne_apply, dif_neg hm]
      simp only [Fin.ext_iff]
    · rw [dif_neg hn]

/-- The transpose of `diag(A, 1)` is `diag(Aᵀ, 1)`. -/
theorem blockOne_transpose (h : m ≤ n) (A : Matrix (Fin m) (Fin m) R) :
    (blockOne h A)ᵀ = blockOne h Aᵀ := by
  ext i j
  rw [transpose_apply, blockOne_apply, blockOne_apply]
  by_cases hm : (i : ℕ) < m ∧ (j : ℕ) < m
  · rw [dif_pos hm, dif_pos hm.symm, transpose_apply]
  · rw [dif_neg hm, dif_neg (fun hh => hm hh.symm)]
    simp only [eq_comm]

/-- The determinant of `diag(A, 1)` is that of `A`. -/
theorem det_blockOne (h : m ≤ n) (A : Matrix (Fin m) (Fin m) R) :
    (blockOne h A).det = A.det := by
  change (reindex (blockOneEquiv h) (blockOneEquiv h) (fromBlocks A 0 0 1)).det = A.det
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- `A ↦ diag(A, 1)` is injective. -/
theorem blockOne_injective (h : m ≤ n) :
    Function.Injective (blockOne (R := R) h) := by
  intro A B hAB
  ext i j
  have := congrFun (congrFun hAB ⟨i, lt_of_lt_of_le i.2 h⟩) ⟨j, lt_of_lt_of_le j.2 h⟩
  rwa [blockOne_apply, blockOne_apply, dif_pos ⟨i.2, j.2⟩, dif_pos ⟨i.2, j.2⟩] at this

/-- `diag(A, 1)` is orthogonal when `A` is. -/
theorem blockOne_mem_orthogonalGroup (h : m ≤ n) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ orthogonalGroup (Fin m) ℝ) : blockOne h A ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff] at hA ⊢
  rw [blockOne_transpose, ← map_mul, hA, map_one]

/-- `diag(A, 1)` has determinant one when `A` has. -/
theorem blockOne_mem_specialOrthogonalGroup (h : m ≤ n) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin m) ℝ) :
    blockOne h A ∈ specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_specialOrthogonalGroup_iff] at hA ⊢
  exact ⟨blockOne_mem_orthogonalGroup h hA.1, (det_blockOne h A).trans hA.2⟩

end Matrix
