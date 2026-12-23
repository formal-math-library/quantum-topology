import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# The adjugate of a matrix with vectors in its kernels

If a row vector is killed by a matrix from the left, the columns of its adjugate are proportional
to each other by that vector, and likewise for rows. So the adjugate of a matrix with vectors in
both kernels is a single minor times the product of the two vectors. Also, a determinant is affine
along a rank-one line.
-/

namespace Canon

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R)

/-- The columns of the adjugate are proportional by a left null vector. -/
theorem adjugate_mul_eq_of_vecMul_eq_zero {v : n → R} (h : v ᵥ* A = 0) (p q r : n) :
    A.adjugate p q * v r = A.adjugate p r * v q := by
  rcases eq_or_ne q r with rfl | hqr
  · rfl
  rw [adjugate_apply, adjugate_apply]
  set e : n → R := Pi.single p 1
  set B := A.updateRow q e with hB
  have hsum : ∑ k, v k • B k = v q • e + (-v q) • A q := by
    have h0 : ∑ k, v k • A k = 0 := by rw [← vecMul_eq_sum]; exact h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at h0 ⊢
    rw [Finset.sum_congr rfl fun k hk => by rw [hB, updateRow_ne (Finset.ne_of_mem_erase hk)],
      eq_neg_of_add_eq_zero_right h0, hB, updateRow_self, neg_smul]
  have hdet := det_updateRow_sum B r v
  rw [hsum, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, smul_eq_mul] at hdet
  have h1 : (B.updateRow r e).det = 0 :=
    det_zero_of_row_eq hqr (by rw [updateRow_ne hqr, hB, updateRow_self, updateRow_self])
  have h2 : (B.updateRow r (A q)).det = -(A.updateRow r e).det := by
    have hperm : B.updateRow r (A q) = (A.updateRow r e).submatrix (Equiv.swap q r) id := by
      ext k j
      rcases eq_or_ne k r with rfl | hkr
      · simp [updateRow_ne hqr]
      rcases eq_or_ne k q with rfl | hkq
      · simp [updateRow_ne hqr, hB]
      · simp [updateRow_ne hkr, Equiv.swap_apply_of_ne_of_ne hkq hkr, hB, updateRow_ne hkq]
    rw [hperm, det_permute, Equiv.Perm.sign_swap hqr]
    simp
  rw [h1, h2] at hdet
  linear_combination -hdet

/-- The rows of the adjugate are proportional by a right null vector. -/
theorem adjugate_mul_eq_of_mulVec_eq_zero {u : n → R} (h : A *ᵥ u = 0) (p q r : n) :
    A.adjugate p q * u r = A.adjugate r q * u p := by
  have := adjugate_mul_eq_of_vecMul_eq_zero Aᵀ (v := u) (by rw [vecMul_transpose, h]) q p r
  simpa [← adjugate_transpose] using this

/-- With null vectors on both sides, the left one `1` at `l`, the adjugate is the minor at `l`
times their product, up to the entry at `l` of the right one. -/
theorem adjugate_eq_of_kernels {u v : n → R} (hu : A *ᵥ u = 0) (hv : v ᵥ* A = 0) {l : n}
    (hl : v l = 1) (p q : n) : A.adjugate p q * u l = A.adjugate l l * (u p * v q) := by
  have h1 := adjugate_mul_eq_of_vecMul_eq_zero A hv p q l
  have h2 := adjugate_mul_eq_of_mulVec_eq_zero A hu p l l
  rw [hl, mul_one] at h1
  linear_combination (u l) * h1 + v q * h2

/-- The determinant is affine along a rank-one line. -/
theorem det_add_smul_rankOne (a b : n → R) (c : R) :
    (A + c • vecMulVec a b).det = A.det + c * ((A + vecMulVec a b).det - A.det) := by
  let row : n ⊕ Unit → R := Sum.elim (fun j => -b j) 0
  let M : Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
    fromBlocks A (replicateCol Unit a) 0 1
  have key : ∀ x : R, (A + x • vecMulVec a b).det =
      (M.updateRow (.inr ()) (Pi.single (.inr ()) 1 + x • row)).det := by
    intro x
    have hM : M.updateRow (.inr ()) (Pi.single (.inr ()) 1 + x • row) =
        fromBlocks A (replicateCol Unit a) (replicateRow Unit (-(x • b))) 1 := by
      ext (i | i) (j | j) <;> simp [M, row]
    rw [hM, det_fromBlocks_one₂₂]
    congr 1
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
    ring
  have h0 := key 0
  have h1 := key 1
  rw [zero_smul, add_zero, zero_smul, add_zero] at h0
  rw [one_smul, one_smul, det_updateRow_add, ← h0] at h1
  rw [key c, det_updateRow_add, det_updateRow_smul, ← h0, h1]
  ring

end Canon
