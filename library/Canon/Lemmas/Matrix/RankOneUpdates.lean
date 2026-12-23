/-
Products of rank-one updates of diagonal matrices, and their determinants.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Products of rank-one updates of diagonal matrices

Let `d k`, `c k`, `f k` be vectors indexed by a finite type `N`, for `k = 0, 1, …`, and let
`E k = diagonal (d k) + c k (f k)ᵀ`.  The product `P n = E (n - 1) * ⋯ * E 0` can be computed
through the `n` scalars `γ k = (f k)ᵀ P k z`, the values that the `k`-th update reads off the
vector `P k z`: they solve a triangular linear system.  In matrix form
`P n = diagonal (∏ k, d k) + Ξ * Γ` and `(1 - Λ) * Γ = Θ`, with `Λ` strictly lower triangular.
When `∏ k, d k = 0` this turns the determinant of `1 - W * P n * V`, for any two matrices `W`
and `V`, into the determinant of the `n`-by-`n` matrix `1 - Λ - Θ * V * W * Ξ`
(`Matrix.det_one_sub_mul_updateProd_mul`).

The file also records that a matrix all of whose rows have sum zero has the same cofactor at
all the places of a row (`Matrix.det_updateRow_single_eq_of_sum_eq_zero`).

## Main definitions

* `Matrix.updateProd d c f k`: the product `E (k - 1) * ⋯ * E 0`.
* `Matrix.updateRead`, `Matrix.updateWrite`, `Matrix.updateInit`, `Matrix.updateLower`: the
  matrices `Γ`, `Ξ`, `Θ` and `Λ`.

## Main statements

* `Matrix.updateProd_eq`: `P n = diagonal (∏ k, d k) + Ξ * Γ`.
* `Matrix.updateRead_eq`: `Γ = Θ + Λ * Γ`.
* `Matrix.det_one_sub_mul_updateProd_mul`: the determinant of `1 - W * P n * V`.
-/

namespace Matrix

open Finset

variable {R : Type*} [CommRing R] {N : Type*}

/-- The product of the diagonal entries `d j r` over `a ≤ j < b`. -/
def updateDiag (d : ℕ → N → R) (a b : ℕ) (r : N) : R := ∏ j ∈ Ico a b, d j r

/-- The empty product of diagonal entries is `1`. -/
theorem updateDiag_self (d : ℕ → N → R) (a : ℕ) (r : N) : updateDiag d a a r = 1 := by
  simp [updateDiag]

/-- The product of the diagonal entries over `a ≤ j < b + 1`, for `a ≤ b`. -/
theorem updateDiag_succ (d : ℕ → N → R) {a b : ℕ} (h : a ≤ b) (r : N) :
    updateDiag d a (b + 1) r = updateDiag d a b r * d b r := by
  unfold updateDiag
  rw [Finset.prod_Ico_succ_top h]

variable [Fintype N] [DecidableEq N]

/-- The product `E (k - 1) * ⋯ * E 0` of the first `k` rank-one updates
`E j = diagonal (d j) + c j (f j)ᵀ` of diagonal matrices. -/
def updateProd (d c f : ℕ → N → R) : ℕ → Matrix N N R
  | 0 => 1
  | k + 1 => (diagonal (d k) + vecMulVec (c k) (f k)) * updateProd d c f k

/-- The row vector that the `k`-th update reads: `(f k)ᵀ` times the product of the first `k`
updates. -/
def updateRow' (d c f : ℕ → N → R) (k : ℕ) (s : N) : R :=
  ∑ r, f k r * updateProd d c f k r s

/-- The entries of the product of the first `k` updates: the product of the diagonal parts,
plus, for every update `i < k`, the column `c i` carried through the later diagonal parts times
the row read by the update `i`. -/
theorem updateProd_apply (d c f : ℕ → N → R) (k : ℕ) (r s : N) :
    updateProd d c f k r s = (if r = s then updateDiag d 0 k r else 0) +
      ∑ i ∈ range k, updateDiag d (i + 1) k r * c i r * updateRow' d c f i s := by
  induction k generalizing r s with
  | zero => simp [updateProd, updateDiag, Matrix.one_apply]
  | succ k ih =>
    have h1 : updateProd d c f (k + 1) r s =
        d k r * updateProd d c f k r s + c k r * updateRow' d c f k s := by
      show ((diagonal (d k) + vecMulVec (c k) (f k)) * updateProd d c f k) r s = _
      rw [Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply]
      congr 1
      rw [updateRow', Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Matrix.vecMulVec_apply]; ring
    rw [h1, ih, Finset.sum_range_succ, updateDiag_self, updateDiag_succ d (Nat.zero_le k),
      mul_add, Finset.mul_sum]
    have h2 : ∀ i ∈ range k, d k r * (updateDiag d (i + 1) k r * c i r * updateRow' d c f i s) =
        updateDiag d (i + 1) (k + 1) r * c i r * updateRow' d c f i s := by
      intro i hi
      rw [updateDiag_succ d (Nat.succ_le_of_lt (Finset.mem_range.1 hi))]
      ring
    rw [Finset.sum_congr rfl h2]
    split_ifs <;> ring

variable (n : ℕ)

/-- The matrix `Γ` of the rows read by the updates `0, …, n - 1`. -/
def updateRead (d c f : ℕ → N → R) : Matrix (Fin n) N R :=
  of fun k s => updateRow' d c f k s

/-- The matrix `Ξ` whose column `i` is the column `c i` carried through the diagonal parts of
the updates `i + 1, …, n - 1`. -/
def updateWrite (d c : ℕ → N → R) : Matrix N (Fin n) R :=
  of fun r i => updateDiag d (i + 1) n r * c i r

/-- The matrix `Θ` whose row `k` is the row `f k` carried through the diagonal parts of the
updates `0, …, k - 1`. -/
def updateInit (d f : ℕ → N → R) : Matrix (Fin n) N R :=
  of fun k s => f k s * updateDiag d 0 k s

/-- The strictly lower triangular matrix `Λ` whose entry `(k, i)`, for `i < k`, is the row
`f k` applied to the column `c i` carried through the diagonal parts of the updates
`i + 1, …, k - 1`. -/
def updateLower (d c f : ℕ → N → R) : Matrix (Fin n) (Fin n) R :=
  of fun k i => if i < k then ∑ r, f k r * (updateDiag d (i + 1) k r * c i r) else 0

/-- The product of `n` rank-one updates of diagonal matrices is the product of the diagonal
parts plus `Ξ * Γ`. -/
theorem updateProd_eq (d c f : ℕ → N → R) :
    updateProd d c f n = diagonal (updateDiag d 0 n) + updateWrite n d c * updateRead n d c f := by
  ext r s
  rw [updateProd_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
    Finset.sum_range]
  rfl

/-- The rows read by the updates solve a triangular system: `Γ = Θ + Λ * Γ`. -/
theorem updateRead_eq (d c f : ℕ → N → R) :
    updateRead n d c f = updateInit n d f + updateLower n d c f * updateRead n d c f := by
  ext k s
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp only [updateRead, updateInit, updateLower, of_apply]
  conv_lhs => rw [updateRow']
  have h1 : ∀ r, f k r * updateProd d c f k r s =
      (if r = s then f k r * updateDiag d 0 k r else 0) +
        ∑ i ∈ range k, f k r * (updateDiag d (i + 1) k r * c i r) * updateRow' d c f i s := by
    intro r
    rw [updateProd_apply, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_add_distrib, Finset.sum_ite_eq' univ s,
    if_pos (Finset.mem_univ s), Finset.sum_comm]
  congr 1
  have h2 : ∀ i : Fin n, (if i < k then ∑ r, f k r * (updateDiag d (i + 1) k r * c i r) else 0) *
      updateRow' d c f i s =
      if (i : ℕ) < k then ∑ r, f k r * (updateDiag d (i + 1) k r * c i r) * updateRow' d c f i s
        else 0 := by
    intro i
    by_cases h : i < k
    · rw [if_pos h, if_pos (Fin.lt_def.1 h), Finset.sum_mul]
    · rw [if_neg h, if_neg (fun h' => h (Fin.lt_def.2 h')), zero_mul]
  rw [Finset.sum_congr rfl fun i _ => h2 i,
    Fin.sum_univ_eq_sum_range (fun i => if i < (k : ℕ) then
      ∑ r, f k r * (updateDiag d (i + 1) k r * c i r) * updateRow' d c f i s else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact ⟨h.trans k.isLt, h⟩
  · intro h
    exact h.2

omit [DecidableEq N] in
/-- The determinant of `1 - Λ` is `1`. -/
theorem det_one_sub_updateLower (d c f : ℕ → N → R) : (1 - updateLower n d c f).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [updateLower]
  · intro i j hij
    have h : i < j := hij
    simp [updateLower, h.ne, not_lt.mpr h.le]

/-- **The determinant of a product of rank-one updates.**  If the diagonal parts of `n`
rank-one updates of diagonal matrices multiply to zero, then for all matrices `W` and `V` the
determinant of `1 - W * P * V`, where `P` is the product of the updates, is the determinant of
the `n`-by-`n` matrix `1 - Λ - Θ * V * W * Ξ`. -/
theorem det_one_sub_mul_updateProd_mul {M : Type*} [Fintype M] [DecidableEq M]
    (d c f : ℕ → N → R) (hd : ∀ r, updateDiag d 0 n r = 0) (W : Matrix M N R)
    (V : Matrix N M R) :
    (1 - W * updateProd d c f n * V).det =
      (1 - updateLower n d c f - updateInit n d f * V * W * updateWrite n d c).det := by
  have h0 : diagonal (updateDiag d 0 n) = (0 : Matrix N N R) := by
    ext r s
    simp [Matrix.diagonal_apply, hd]
  have h1 : W * updateProd d c f n * V =
      (W * updateWrite n d c) * (updateRead n d c f * V) := by
    rw [updateProd_eq, h0, zero_add]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.det_one_sub_mul_comm, ← one_mul (Matrix.det _), ← det_one_sub_updateLower n d c f,
    ← Matrix.det_mul]
  congr 1
  have h2 := updateRead_eq n d c f
  have h3 : updateInit n d f = (1 - updateLower n d c f) * updateRead n d c f := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq h2.symm
  rw [h3]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-! ### Cofactors of a matrix whose rows have sum zero -/

/-- The determinant of a square matrix that kills the vector with all entries `1` is zero. -/
theorem det_eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι R) (h : ∀ i, ∑ j, A i j = 0) : A.det = 0 := by
  have h1 : A *ᵥ (fun _ => (1 : R)) = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using h i
  have h2 := congrArg (fun B : Matrix ι ι R => B *ᵥ (fun _ => (1 : R))) (Matrix.adjugate_mul A)
  simp only [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h2
  have h3 := congrFun h2 (Classical.arbitrary ι)
  simpa using h3.symm

/-- If all the rows of a square matrix have sum zero, the cofactors at two places of the same
row agree: replacing the row `k` by the `j`-th or by the `j'`-th unit vector gives the same
determinant. -/
theorem det_updateRow_single_eq_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (h : ∀ i, ∑ j, A i j = 0) (k j j' : ι) :
    (A.updateRow k (Pi.single j 1)).det = (A.updateRow k (Pi.single j' 1)).det := by
  have : Nonempty ι := ⟨k⟩
  have h1 : (Pi.single j 1 : ι → R) = (Pi.single j 1 - Pi.single j' 1) + Pi.single j' 1 := by
    abel
  rw [h1, Matrix.det_updateRow_add, add_eq_right]
  refine det_eq_zero_of_sum_eq_zero _ fun i => ?_
  by_cases hik : i = k
  · subst hik
    simp [Matrix.updateRow_self, Finset.sum_sub_distrib]
  · simp only [Matrix.updateRow_ne hik]
    exact h i

end Matrix
