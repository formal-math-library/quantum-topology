import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrices of two by two blocks of the same size

The index set of `2 * m + 2` elements is the union of two blocks of `m + 1` elements. Diagonal
matrices, and the matrices with one entry inside a block, are sums of Kronecker products. The
exchange of the blocks is conjugate to a matrix with scalar blocks.

## Main definitions

* `MainEquivalence.blockEquiv`: the two blocks of indices.
* `MainEquivalence.blockMatrix`: Kronecker products.
* `MainEquivalence.blockSwap`: the exchange of the blocks.
* `MainEquivalence.blockRoot`: the pairs of neighbours inside the blocks.

## Main results

* `MainEquivalence.exists_rotation_eq`: the rotation by a right angle is diagonalisable.
-/

noncomputable section

open Matrix Kronecker

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] {m : ℕ}

/-- The indices of two blocks of the same size. -/
def blockEquiv (m : ℕ) : Fin 2 × Fin (m + 1) ≃ Fin (2 * m + 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

/-- The pairs of neighbours inside the blocks, numbered by their first elements. -/
def blockRoot (a : Fin 2) (i : Fin m) : Fin (2 * m + 1) :=
  ⟨i + (m + 1) * a, by have := i.2; have := a.2; interval_cases (a : ℕ) <;> omega⟩

/-- The first element of a pair. -/
theorem castSucc_blockRoot (a : Fin 2) (i : Fin m) :
    (blockRoot a i).castSucc = blockEquiv m (a, i.castSucc) :=
  rfl

/-- The second element of a pair. -/
theorem succ_blockRoot (a : Fin 2) (i : Fin m) :
    (blockRoot a i).succ = blockEquiv m (a, i.succ) :=
  Fin.ext (Nat.add_right_comm _ _ _)

/-- The exchange of the two blocks. -/
def blockSwap (m : ℕ) : Equiv.Perm (Fin (2 * m + 1 + 1)) :=
  (blockEquiv m).symm.trans (((Equiv.swap 0 1).prodCongr (Equiv.refl _)).trans (blockEquiv m))

theorem blockSwap_apply (a : Fin 2) (i : Fin (m + 1)) :
    blockSwap m (blockEquiv m (a, i)) = blockEquiv m (Equiv.swap 0 1 a, i) := by
  simp [blockSwap]

theorem blockSwap_blockSwap (i) : blockSwap m (blockSwap m i) = i := by
  obtain ⟨⟨a, i⟩, rfl⟩ := (blockEquiv m).surjective i
  rw [blockSwap_apply, blockSwap_apply, Equiv.swap_apply_self]

/-- The Kronecker product of a matrix with two rows with another one. -/
def blockMatrix (g : Matrix (Fin 2) (Fin 2) k) (v : Matrix (Fin (m + 1)) (Fin (m + 1)) k) :
    Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) k :=
  (g ⊗ₖ v).reindex (blockEquiv m) (blockEquiv m)

theorem blockMatrix_mul (g g' : Matrix (Fin 2) (Fin 2) k)
    (v v' : Matrix (Fin (m + 1)) (Fin (m + 1)) k) :
    blockMatrix g v * blockMatrix g' v' = blockMatrix (g * g') (v * v') := by
  simp [blockMatrix, Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]

/-- A matrix with scalar blocks and determinant one. -/
theorem det_blockMatrix {g : Matrix (Fin 2) (Fin 2) k} (hg : g.det = 1) :
    (blockMatrix (m := m) g 1).det = 1 := by
  rw [blockMatrix, Matrix.det_reindex_self, Matrix.det_kronecker, hg, one_pow, det_one, one_pow,
    one_mul]

/-- Diagonal matrices. -/
theorem diagonal_eq_blockMatrix (d : Fin (2 * m + 1 + 1) → k) :
    diagonal d = blockMatrix (single 0 0 1) (diagonal fun i ↦ d (blockEquiv m (0, i))) +
      blockMatrix (single 1 1 1) (diagonal fun i ↦ d (blockEquiv m (1, i))) := by
  ext i j
  obtain ⟨⟨a, i⟩, rfl⟩ := (blockEquiv m).surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := (blockEquiv m).surjective j
  simp [blockMatrix, diagonal_apply, single_apply, kroneckerMap_apply]
  fin_cases a <;> fin_cases b <;> simp

/-- Matrices with the same diagonal blocks. -/
theorem blockMatrix_add_blockMatrix (v : Matrix (Fin (m + 1)) (Fin (m + 1)) k) :
    blockMatrix (single 0 0 1) v + blockMatrix (single 1 1 1) v = blockMatrix 1 v := by
  have h : (single 0 0 1 + single 1 1 1 : Matrix (Fin 2) (Fin 2) k) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [← h, blockMatrix, blockMatrix, blockMatrix, add_kronecker]
  rfl

/-- Matrices with one entry. -/
theorem single_eq_blockMatrix (a : Fin 2) (i j : Fin (m + 1)) :
    single (blockEquiv m (a, i)) (blockEquiv m (a, j)) (1 : k) =
      blockMatrix (single a a 1) (single i j 1) := by
  ext i' j'
  obtain ⟨⟨b, i'⟩, rfl⟩ := (blockEquiv m).surjective i'
  obtain ⟨⟨c, j'⟩, rfl⟩ := (blockEquiv m).surjective j'
  simp [blockMatrix, single_apply, kroneckerMap_apply]
  grind

variable [CharZero k]

/-- A vector with equal coordinates and sum zero vanishes. -/
theorem eq_zero_of_castSucc_eq_succ {n : ℕ} {δ : Fin (n + 1) → k}
    (h : ∀ i : Fin n, δ i.castSucc = δ i.succ) (h0 : ∑ i, δ i = 0) : δ = 0 := by
  have h1 (i) : δ i = δ 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← h, ih]
  have h2 : ((n + 1 : ℕ) : k) * δ 0 = 0 := by simpa [h1] using h0
  exact funext fun i ↦
    (h1 i).trans ((mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (by omega)))

/-- The rotation by a right angle is conjugate to a diagonal matrix. -/
theorem exists_rotation_eq [IsAlgClosed k] :
    ∃ (g : Matrix (Fin 2) (Fin 2) k) (z : Fin 2 → k), g.det = 1 ∧ (diagonal z).det = 1 ∧
      !![0, 1; -1, 0] * g = g * diagonal z := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) two_pos
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-2 * i)⁻¹ two_pos
  refine ⟨c • !![1, 1; i, -i], ![i, -i], ?_, ?_, ?_⟩
  · rw [det_smul, Fintype.card_fin, hc, det_fin_two_of]
    field_simp
    ring
  · simp [← sq, hi]
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [← sq, hi]

end MainEquivalence

end
