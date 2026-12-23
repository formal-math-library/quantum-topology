import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant of a cabled matrix

A square matrix `T` with zero diagonal is cabled by replacing every index `i` by `N` copies
`(c, i)`: the entries between copies of different indices are those of `T`, and between two
copies `(c, i)` and `(e, i)` of the same index the entry is `1` if `e < c` and `0` otherwise
when `i` is marked, and `1` if `c < e` and `0` otherwise when it is not. For arbitrary
elements `y (c, i)` the determinant `det (1 + cabled matrix * diagonal y)` equals
`det (1 + T * diagonal z)` with `z i = 1 - ∏ c, (1 - y (c, i))`.
-/

namespace WKnot

open Finset

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- The cabled matrix of a square matrix `T`, with `N` copies of every index. -/
def cableSpanMatrix (N : ℕ) (T : Matrix I I R) (up : I → Prop) [DecidablePred up] :
    Matrix (Fin N × I) (Fin N × I) R :=
  Matrix.of fun p q =>
    if p.2 = q.2 then
      if up p.2 then (if q.1 < p.1 then 1 else 0) else (if p.1 < q.1 then 1 else 0)
    else T p.2 q.2

section Telescope

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Telescoping: `∏ e < c, (1 - y e) + ∑ e < c, y e * ∏ d < e, (1 - y d) = 1`. -/
theorem prod_lt_add_sum_lt_mul_prod_lt (y : ι → R) (c : ι) :
    ∏ e with e < c, (1 - y e) + ∑ e with e < c, y e * ∏ d with d < e, (1 - y d) = 1 := by
  rw [Finset.prod_one_sub_ordered]
  have h : ∀ e ∈ univ.filter (· < c),
      y e * ∏ j ∈ (univ.filter (· < c)).filter (· < e), (1 - y j) =
        y e * ∏ d with d < e, (1 - y d) := by
    intro e he
    have hec : e < c := by simpa using he
    congr 2
    ext d
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hd => hd.trans hec
  rw [Finset.sum_congr rfl h]
  ring

/-- Telescoping: `∑ c, y c * ∏ d < c, (1 - y d) = 1 - ∏ c, (1 - y c)`. -/
theorem sum_mul_prod_lt (y : ι → R) :
    ∑ c, y c * ∏ d with d < c, (1 - y d) = 1 - ∏ c, (1 - y c) := by
  rw [Finset.prod_one_sub_ordered]
  ring

/-- Telescoping from above: `∏ e > c, (1 - y e) + ∑ e > c, y e * ∏ d > e, (1 - y d) = 1`. -/
theorem prod_gt_add_sum_gt_mul_prod_gt (y : ι → R) (c : ι) :
    ∏ e with c < e, (1 - y e) + ∑ e with c < e, y e * ∏ d with e < d, (1 - y d) = 1 :=
  prod_lt_add_sum_lt_mul_prod_lt (ι := ιᵒᵈ) y c

/-- Telescoping from above: `∑ c, y c * ∏ d > c, (1 - y d) = 1 - ∏ c, (1 - y c)`. -/
theorem sum_mul_prod_gt (y : ι → R) :
    ∑ c, y c * ∏ d with c < d, (1 - y d) = 1 - ∏ c, (1 - y c) :=
  sum_mul_prod_lt (ι := ιᵒᵈ) y

end Telescope

section Cable

variable (N : ℕ) (up : I → Prop) [DecidablePred up] (y : Fin N × I → R)

/-- The block of the index `i` in `1 + cabled matrix * diagonal y`: a triangular matrix with
ones on the diagonal. -/
def cableSpanBlock (i : I) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun c e =>
    (if c = e then 1 else 0) +
      (if up i then (if e < c then 1 else 0) else (if c < e then 1 else 0)) * y (e, i)

/-- The weight of the copy `(c, i)`: the product of `1 - y (e, i)` over the copies `(e, i)`
below it when `i` is marked, and above it when it is not. -/
def cableSpanWeight (p : Fin N × I) : R :=
  if up p.2 then ∏ e with e < p.1, (1 - y (e, p.2)) else ∏ e with p.1 < e, (1 - y (e, p.2))

omit [Fintype I] [DecidableEq I] in
/-- Every block has determinant one. -/
theorem det_cableSpanBlock (i : I) : (cableSpanBlock N up y i).det = 1 := by
  by_cases h : up i
  · rw [Matrix.det_of_isLowerTriangular]
    · simp [cableSpanBlock, h]
    · intro c e hce
      have hce' : c < e := hce
      simp [cableSpanBlock, h, hce'.ne, hce'.not_gt]
  · rw [Matrix.det_of_isUpperTriangular]
    · simp [cableSpanBlock, h]
    · intro c e hec
      have hec' : e < c := hec
      simp [cableSpanBlock, h, hec'.ne', hec'.not_gt]

omit [Fintype I] [DecidableEq I] in
/-- Every block sends the weights of the copies of its index to the constant one. -/
theorem sum_cableSpanBlock_mul_cableSpanWeight (i : I) (c : Fin N) :
    ∑ e, cableSpanBlock N up y i c e * cableSpanWeight N up y (e, i) = 1 := by
  by_cases h : up i
  · simp only [cableSpanBlock, cableSpanWeight, h, if_true, Matrix.of_apply, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ]
    rw [← Finset.sum_filter]
    exact prod_lt_add_sum_lt_mul_prod_lt (fun e => y (e, i)) c
  · simp only [cableSpanBlock, cableSpanWeight, h, if_false, Matrix.of_apply, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ]
    rw [← Finset.sum_filter]
    exact prod_gt_add_sum_gt_mul_prod_gt (fun e => y (e, i)) c

omit [Fintype I] [DecidableEq I] in
/-- The weighted sum of the `y (c, i)` over the copies of `i` is `1 - ∏ c, (1 - y (c, i))`. -/
theorem sum_mul_cableSpanWeight (i : I) :
    ∑ c, y (c, i) * cableSpanWeight N up y (c, i) = 1 - ∏ c, (1 - y (c, i)) := by
  by_cases h : up i
  · simp only [cableSpanWeight, h, if_true]
    exact sum_mul_prod_lt (fun e => y (e, i))
  · simp only [cableSpanWeight, h, if_false]
    exact sum_mul_prod_gt (fun e => y (e, i))

/-- The matrix with the blocks `cableSpanBlock` on the diagonal has determinant one. -/
theorem det_blockDiagonal_cableSpanBlock :
    (Matrix.blockDiagonal (cableSpanBlock N up y)).det = 1 := by
  rw [Matrix.det_blockDiagonal]
  exact Finset.prod_eq_one fun i _ => det_cableSpanBlock N up y i

/-- The block diagonal matrix of the blocks `cableSpanBlock` sends the weights of the copies of
each index to the constant one on these copies. -/
theorem blockDiagonal_cableSpanBlock_mul_cableSpanWeight :
    Matrix.blockDiagonal (cableSpanBlock N up y) *
        (Matrix.of fun (p : Fin N × I) (j : I) =>
          if p.2 = j then cableSpanWeight N up y p else 0) =
      Matrix.of fun (p : Fin N × I) (j : I) => if p.2 = j then (1 : R) else 0 := by
  ext p j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single p.2]
  · simp only [Matrix.blockDiagonal_apply, Matrix.of_apply, if_true]
    by_cases hj : p.2 = j
    · simp only [hj, if_true]
      rw [← hj]
      exact sum_cableSpanBlock_mul_cableSpanWeight N up y p.2 p.1
    · simp [hj]
  · intro k _ hk
    simp [Matrix.blockDiagonal_apply, Ne.symm hk]
  · intro h
    exact absurd (mem_univ _) h

end Cable

/-- The determinant of `1 + cabled matrix * diagonal y` is that of `1 + T * diagonal z` with
`z i = 1 - ∏ c, (1 - y (c, i))`. -/
theorem det_one_add_cableSpanMatrix_mul_diagonal (N : ℕ) (T : Matrix I I R)
    (hT : ∀ i, T i i = 0) (up : I → Prop) [DecidablePred up] (y : Fin N × I → R) :
    (1 + cableSpanMatrix N T up * Matrix.diagonal y).det =
      (1 + T * Matrix.diagonal fun i => 1 - ∏ c : Fin N, (1 - y (c, i))).det := by
  set P : Matrix (Fin N × I) (Fin N × I) R := Matrix.blockDiagonal (cableSpanBlock N up y) with hP
  set G : Matrix (Fin N × I) I R :=
    Matrix.of fun (p : Fin N × I) (j : I) =>
      if p.2 = j then cableSpanWeight N up y p else 0 with hG
  set V : Matrix (Fin N × I) I R :=
    Matrix.of fun (p : Fin N × I) (j : I) => if p.2 = j then (1 : R) else 0 with hV
  set Y : Matrix I (Fin N × I) R :=
    Matrix.of fun (j : I) (q : Fin N × I) => if q.2 = j then y q else 0 with hY
  have hPG : P * G = V := blockDiagonal_cableSpanBlock_mul_cableSpanWeight N up y
  have hVTY : ∀ p q, (V * T * Y) p q = T p.2 q.2 * y q := by
    intro p q
    simp [Matrix.mul_apply, hV, hY]
  have hM : 1 + cableSpanMatrix N T up * Matrix.diagonal y = P + V * T * Y := by
    ext p q
    rw [Matrix.add_apply, Matrix.add_apply, hVTY, Matrix.mul_diagonal, hP,
      Matrix.blockDiagonal_apply, Matrix.one_apply]
    obtain ⟨c, i⟩ := p
    obtain ⟨e, j⟩ := q
    by_cases hij : i = j
    · subst hij
      by_cases hce : c = e
      · simp [cableSpanMatrix, cableSpanBlock, hT, hce]
      · simp [cableSpanMatrix, cableSpanBlock, hT, hce]
    · simp [cableSpanMatrix, hij]
  have hYG : Y * G = Matrix.diagonal fun i => 1 - ∏ c : Fin N, (1 - y (c, i)) := by
    ext j k
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        simpa [hY, hG] using sum_mul_cableSpanWeight N up y j
      · simp [hY, hG, hjk]
    · intro i _ hi
      simp [hY, hi]
    · intro h
      exact absurd (mem_univ _) h
  calc (1 + cableSpanMatrix N T up * Matrix.diagonal y).det
      = (P * (1 + G * (T * Y))).det := by
        rw [hM, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hPG, Matrix.mul_assoc]
    _ = (1 + G * (T * Y)).det := by
        rw [Matrix.det_mul, hP, det_blockDiagonal_cableSpanBlock, one_mul]
    _ = (1 + T * Y * G).det := Matrix.det_one_add_mul_comm _ _
    _ = (1 + T * Matrix.diagonal fun i => 1 - ∏ c : Fin N, (1 - y (c, i))).det := by
        rw [Matrix.mul_assoc, hYG]

end WKnot
