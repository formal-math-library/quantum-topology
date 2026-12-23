/-
A divisibility for determinants: a square matrix whose rows span everything together with one
more row.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# The determinant of a matrix that spans up to one vector

If the rows of a square matrix `B` and one vector `r` span all of `Rⁿ`, and `d • r` is a
combination of the rows of `B`, then `det B` divides `d`.  This is the linear algebra behind the
bound that a filling along a slope puts on an Alexander polynomial.

## Main results

* `Matrix.det_dvd_of_mul_add_vecMulVec_eq_one`: the divisibility.
* `Matrix.det_mul_apply_last_eq`: if `B` sends a vector `v` to a multiple of the last basis
  vector, the last coordinate of `v` times `det B` is that multiple times the leading minor.
-/

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The adjugate of `1 - u ⊗ v` fixes `u`. -/
theorem adjugate_one_sub_vecMulVec_mulVec (u v : n → R) :
    (1 - vecMulVec u v).adjugate *ᵥ u = u := by
  rw [← cramer_eq_adjugate_mulVec]
  funext i
  rw [cramer_apply, ← det_transpose, ← updateRow_transpose]
  rw [det_eq_of_forall_row_eq_smul_add_const (B := updateRow 1 i u)
    (fun j => if j = i then 0 else -v j) i (if_pos rfl) fun j k => ?_]
  · rw [show updateRow (1 : Matrix n n R) i u = updateRow (1 : Matrix n n R)ᵀ i u by
      rw [transpose_one], ← cramer_transpose_apply, transpose_transpose, cramer_one]
    rfl
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, one_apply, vecMulVec_apply]
      ring

/-- If the rows of `B` and one vector `r` span everything and `d • r` is a combination of the rows
of `B`, then `det B` divides `d`. -/
theorem det_dvd_of_mul_add_vecMulVec_eq_one {B C : Matrix n n R} {β r c : n → R} {d : R}
    (h : C * B + vecMulVec β r = 1) (hd : d • r = c ᵥ* B) : B.det ∣ d := by
  have hX : C * B = 1 - vecMulVec β r := eq_sub_of_add_eq h
  have hdet : (C * B).det = 1 - r ⬝ᵥ β := by
    have e : (1 : Matrix n n R) - vecMulVec β r =
        1 + replicateCol Unit (-β) * replicateRow Unit r := by
      rw [← vecMulVec_eq, neg_vecMulVec, sub_eq_add_neg]
    rw [hX, e, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, sub_eq_add_neg]
  have hadj : r ⬝ᵥ ((C * B).adjugate *ᵥ β) = r ⬝ᵥ β := by
    rw [hX, adjugate_one_sub_vecMulVec_mulVec]
  refine ⟨d * C.det + c ⬝ᵥ (C.adjugate *ᵥ β), ?_⟩
  have hsplit : d * (r ⬝ᵥ ((C * B).adjugate *ᵥ β)) = B.det * (c ⬝ᵥ (C.adjugate *ᵥ β)) := by
    rw [← smul_eq_mul, ← smul_dotProduct, hd, adjugate_mul_distrib, ← dotProduct_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ B, mul_adjugate, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [hadj] at hsplit
  rw [det_mul] at hdet
  linear_combination (-d) * hdet + hsplit

/-- If `B` sends `v` to `a` times the last basis vector, then `det B` times the last coordinate of
`v` is `a` times the minor of the leading rows and columns. -/
theorem det_mul_apply_last_eq {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    {v : Fin (m + 1) → R} {a : R} (h : B *ᵥ v = Pi.single (Fin.last m) a) :
    B.det * v (Fin.last m) = a * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  have e := congrArg (fun w : Fin (m + 1) → R => w (Fin.last m))
    (congrArg (B.adjugate *ᵥ ·) h)
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, col_apply] at e
  rw [e, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last, Even.neg_one_pow
    ⟨m, rfl⟩, one_mul, mul_comm]

end Matrix
