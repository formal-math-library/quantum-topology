/-
The determinant of a cyclic block matrix.

Lemma-level file: no notion of the library is defined here.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The determinant of a cyclic block matrix

For square matrices `M 0, …, M T` the cyclic block matrix on `Fin (T + 1) × ι` sends the slice
`t` to the slice `t + 1` by `M t`.  Its `det (1 - ·)` is `det (1 - M T * ⋯ * M 0)`.

## Main results

* `Matrix.det_one_sub_cyclicBlock`
-/

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block matrix with the block `M s` in the row of slices `s + 1` and the column of slices
`s`, cyclically. -/
def cyclicBlock {T : ℕ} (M : Fin (T + 1) → Matrix ι ι R) :
    Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R :=
  of fun p q => if p.1 = q.1 + 1 then M q.1 p.2 q.2 else 0

/-- The product `M (t - 1) * ⋯ * M 0` of the first `t` of a sequence of matrices. -/
def chainProd (M : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | t + 1 => M t * chainProd M t

/-- **The determinant of a cyclic block matrix.** -/
theorem det_one_sub_cyclicBlock (T : ℕ) (M : ℕ → Matrix ι ι R) :
    det (1 - cyclicBlock fun s : Fin (T + 1) => M s) = det (1 - chainProd M (T + 1)) := by
  classical
  let N : Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R :=
    of fun p q => if (p.1 : ℕ) = q.1 + 1 then M q.1 p.2 q.2 else 0
  let U : Matrix (Fin (T + 1) × ι) ι R := of fun p j => if p.1 = 0 ∧ p.2 = j then 1 else 0
  let W : Matrix ι (Fin (T + 1) × ι) R := of fun i q => if q.1 = Fin.last T then M T i q.2 else 0
  let V : Matrix (Fin (T + 1) × ι) ι R := of fun p j => chainProd M p.1 p.2 j
  have hsplit : (cyclicBlock fun s : Fin (T + 1) => M s) = N + U * W := by
    ext p q
    obtain ⟨s, i⟩ := p
    obtain ⟨t, j⟩ := q
    have hUW : (U * W) (s, i) (t, j) = if s = 0 ∧ t = Fin.last T then M T i j else 0 := by
      simp only [mul_apply, U, W, of_apply]
      by_cases h : s = 0 <;> simp [h]
    rw [add_apply, hUW]
    simp only [cyclicBlock, N, of_apply]
    rcases lt_or_eq_of_le (Fin.is_le t) with h | h
    · have ht : t ≠ Fin.last T := fun h' => by simp [h'] at h
      have hv : ((t + 1 : Fin (T + 1)) : ℕ) = t + 1 :=
        Fin.val_add_one_of_lt (Fin.val_fin_lt.mp (by simpa using h))
      simp only [Fin.ext_iff, hv, ht, and_false, if_false, add_zero]
    · have ht : t = Fin.last T := Fin.ext (by simpa using h)
      subst ht
      have hne : (s : ℕ) ≠ T + 1 := s.is_lt.ne
      simp [Fin.last_add_one, hne]
  have hN : det (1 - N) = 1 := by
    have hb : BlockTriangular (1 - N) (fun p => OrderDual.toDual p.1) := by
      intro p q hpq
      have h : (p.1 : Fin (T + 1)) < q.1 := hpq
      have h1 : p ≠ q := fun e => by simp [e] at h
      simp only [sub_apply, one_apply_ne h1, N, of_apply]
      rw [if_neg (by omega), sub_zero]
    rw [hb.det_fintype]
    refine Finset.prod_eq_one fun k _ => ?_
    have h1 : toSquareBlock (1 - N) (fun p => OrderDual.toDual p.1) k = 1 := by
      ext ⟨p, hp⟩ ⟨q, hq⟩
      have hpq : p.1 = q.1 := OrderDual.toDual.injective (hp.trans hq.symm)
      simp only [toSquareBlock_def, of_apply, sub_apply, N, hpq]
      rw [if_neg (by omega), sub_zero]
      simp [one_apply, Subtype.ext_iff]
    rw [h1, det_one]
  have hV : (1 - N) * V = U := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    ext p j
    obtain ⟨s, i⟩ := p
    rw [sub_apply]
    simp only [mul_apply, N, V, U, of_apply, ite_mul, zero_mul, Fintype.sum_prod_type]
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
    · simp [chainProd, one_apply]
    · rw [Finset.sum_eq_single s'.castSucc]
      · simp [chainProd, mul_apply, Fin.succ_ne_zero]
      · intro t _ ht
        refine Finset.sum_eq_zero fun k _ => if_neg ?_
        intro h
        exact ht (Fin.ext (by simp at h ⊢; omega))
      · simp
  have hWV : W * V = chainProd M (T + 1) := by
    ext i j
    simp [W, V, mul_apply, Fintype.sum_prod_type, chainProd]
  have hfac : (1 - N) - U * W = (1 - N) * (1 - V * W) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV]
  rw [hsplit, ← sub_sub, hfac, det_mul, hN, one_mul, det_one_sub_mul_comm, hWV]

end Matrix
