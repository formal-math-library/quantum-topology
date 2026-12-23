/-
Paths of matrices to those of permutations, compatible with one more coordinate.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames

/-!
# Paths to permutations

The matrix of a permutation, with a sign of the first coordinate that makes the determinant one, is
joined to the identity through invertible matrices.  The path of a permutation that fixes the last
coordinate is the path of its restriction to the others.

## Main definitions

* `RefinedNotions.SignedNaturality.joinPerm`, `RefinedNotions.SignedNaturality.joinMatrix`: permutations
  and matrices of two sets of coordinates.
* `RefinedNotions.SignedNaturality.turnPath`: the path of a permutation.

## Main results

* `RefinedNotions.SignedNaturality.turnPath_joinPerm`: one more coordinate.
-/

open FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d n : ℕ}

/-- Permutations of the first and of the last coordinates. -/
def joinPerm (π : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (d + n)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr π τ)

/-- Matrices of the first and of the last coordinates. -/
def joinMatrix (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (d + n)) (Fin (d + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

section Join

variable (π : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin n)) (A : Matrix (Fin d) (Fin d) ℝ)
  (B : Matrix (Fin n) (Fin n) ℝ)

/-- The first coordinates. -/
@[simp]
theorem joinPerm_castAdd (k : Fin d) : joinPerm π τ (Fin.castAdd n k) = Fin.castAdd n (π k) := by
  simp [joinPerm, Equiv.permCongr_apply]

/-- The last coordinates. -/
@[simp]
theorem joinPerm_natAdd (k : Fin n) : joinPerm π τ (Fin.natAdd d k) = Fin.natAdd d (τ k) := by
  simp [joinPerm, Equiv.permCongr_apply]

/-- The sign is the product of the signs. -/
theorem sign_joinPerm :
    Equiv.Perm.sign (joinPerm π τ) = Equiv.Perm.sign π * Equiv.Perm.sign τ := by
  rw [joinPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- The entries of the first coordinates. -/
@[simp]
theorem joinMatrix_castAdd (i j : Fin d) :
    joinMatrix A B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp [joinMatrix]

/-- The entries of the last coordinates. -/
@[simp]
theorem joinMatrix_natAdd (i j : Fin n) :
    joinMatrix A B (Fin.natAdd d i) (Fin.natAdd d j) = B i j := by
  simp [joinMatrix]

/-- The other entries are zero. -/
@[simp]
theorem joinMatrix_castAdd_natAdd (i : Fin d) (j : Fin n) :
    joinMatrix A B (Fin.castAdd n i) (Fin.natAdd d j) = 0 := by
  simp [joinMatrix]

/-- The other entries are zero. -/
@[simp]
theorem joinMatrix_natAdd_castAdd (i : Fin n) (j : Fin d) :
    joinMatrix A B (Fin.natAdd d i) (Fin.castAdd n j) = 0 := by
  simp [joinMatrix]

/-- The determinant is the product of the determinants. -/
theorem det_joinMatrix : (joinMatrix A B).det = A.det * B.det := by
  rw [joinMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- The identity. -/
theorem joinMatrix_one : joinMatrix (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
    1 := by
  rw [joinMatrix, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Diagonal matrices. -/
theorem joinMatrix_diagonal (u : Fin d → ℝ) (w : Fin n → ℝ) :
    joinMatrix (Matrix.diagonal u) (Matrix.diagonal w) = Matrix.diagonal (Fin.append u w) := by
  rw [joinMatrix, Matrix.fromBlocks_diagonal, Matrix.reindex_apply,
    Matrix.submatrix_diagonal_equiv]
  congr 1
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp

end Join

/-- The sign of the first coordinate is that of the permutation, the others are one. -/
def evenSign (π : Equiv.Perm (Fin d)) (k : Fin d) : ℝ :=
  if (k : ℕ) = 0 then (Equiv.Perm.sign π : ℤ) else 1

/-- The signs are one or minus one. -/
theorem evenSign_eq_or (π : Equiv.Perm (Fin d)) (k : Fin d) :
    evenSign π k = 1 ∨ evenSign π k = -1 := by
  unfold evenSign
  split_ifs
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  · exact Or.inl rfl

/-- The matrix of a permutation with these signs has the determinant one. -/
theorem det_evenSign (π : Equiv.Perm (Fin d)) :
    ((Matrix.diagonal (evenSign π)).submatrix π id).det = 1 := by
  rw [Matrix.det_permute, Matrix.det_diagonal]
  obtain _ | d := d
  · simp [Subsingleton.elim π 1]
  · rw [Fin.prod_univ_succ, Finset.prod_eq_one fun k _ => by simp [evenSign]]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [evenSign, h]

/-- One more coordinate does not change the signs. -/
theorem evenSign_joinPerm (π : Equiv.Perm (Fin d)) :
    evenSign (joinPerm π (1 : Equiv.Perm (Fin 1))) = Fin.snoc (evenSign π) 1 := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.snoc_last, evenSign, sign_joinPerm]
    obtain _ | d := d
    · simp [Subsingleton.elim π 1]
    · simp
  · rw [Fin.snoc_castSucc]
    simp [evenSign, sign_joinPerm]

/-- The matrix of a permutation with signs and one more coordinate. -/
theorem submatrix_joinPerm (π : Equiv.Perm (Fin d)) :
    (Matrix.diagonal (evenSign (joinPerm π (1 : Equiv.Perm (Fin 1))))).submatrix
        (joinPerm π (1 : Equiv.Perm (Fin 1))) id =
      joinMatrix ((Matrix.diagonal (evenSign π)).submatrix π id) 1 := by
  have h1 : ∀ k : Fin d, evenSign (joinPerm π (1 : Equiv.Perm (Fin 1))) (Fin.castAdd 1 k) =
      evenSign π k := fun k => by rw [evenSign_joinPerm]; exact Fin.snoc_castSucc _ _ _
  have h2 : ∀ k : Fin 1, evenSign (joinPerm π (1 : Equiv.Perm (Fin 1))) (Fin.natAdd d k) = 1 :=
    fun k => by rw [Subsingleton.elim k 0, evenSign_joinPerm]; exact Fin.snoc_last _ _
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [Matrix.diagonal_apply, h1]
  · simp [Fin.ext_iff, (π i).2.ne]
  · simp [Fin.ext_iff, j.2.ne']
  · simp [h2, Subsingleton.elim i j]

open Classical in
/-- A path of invertible matrices from the identity to the matrix of a permutation with signs, the
same for a permutation that fixes the last coordinate and its restriction. -/
def turnPath : ∀ {d : ℕ}, Equiv.Perm (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => fun _ => 1
  | _ + 1, π =>
    if h : ∃ π₀, joinPerm π₀ (1 : Equiv.Perm (Fin 1)) = π then
      fun t => joinMatrix (turnPath h.choose t) 1
    else (exists_smoothPath_of_det_pos ((det_evenSign π).symm ▸ one_pos)).choose

/-- **One more coordinate.** -/
theorem turnPath_joinPerm (π : Equiv.Perm (Fin d)) (t : ℝ) :
    turnPath (joinPerm π (1 : Equiv.Perm (Fin 1))) t = joinMatrix (turnPath π t) 1 := by
  have h : ∃ π₀, joinPerm π₀ (1 : Equiv.Perm (Fin 1)) = joinPerm π 1 := ⟨π, rfl⟩
  have he : h.choose = π := Equiv.ext fun k => by
    have := congrArg (fun σ => σ (Fin.castAdd 1 k)) h.choose_spec
    simpa using this
  rw [turnPath, dif_pos h, he]

/-- The path is smooth, from the identity to the matrix, through invertible matrices. -/
theorem turnPath_spec (π : Equiv.Perm (Fin d)) :
    (∀ i j, ContDiff ℝ ∞ fun t => turnPath π t i j) ∧ turnPath π 0 = 1 ∧
      turnPath π 1 = (Matrix.diagonal (evenSign π)).submatrix π id ∧
      ∀ t, (turnPath π t).det ≠ 0 := by
  induction d with
  | zero =>
    exact ⟨fun i => i.elim0, Subsingleton.elim _ _, Subsingleton.elim _ _, fun t => by simp⟩
  | succ d ih =>
    by_cases h : ∃ π₀, joinPerm π₀ (1 : Equiv.Perm (Fin 1)) = π
    · obtain ⟨π₀, rfl⟩ := h
      obtain ⟨hc, h0, h1, hd⟩ := ih π₀
      have e := turnPath_joinPerm π₀
      refine ⟨fun i j => ?_, ?_, ?_, fun t => ?_⟩
      · simp only [e]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa using hc i j
        all_goals simpa using contDiff_const
      · rw [e, h0, joinMatrix_one]
      · rw [e, h1, submatrix_joinPerm]
      · rw [e, det_joinMatrix, Matrix.det_one, mul_one]
        exact hd t
    · rw [turnPath, dif_neg h]
      exact (exists_smoothPath_of_det_pos ((det_evenSign π).symm ▸ one_pos)).choose_spec

end RefinedNotions.SignedNaturality

end
