import Canon.Lemmas.MatrixFactorization.QuotientBases
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# The two adapted bases of a quotient by a monic polynomial: inverses and degrees

For a monic polynomial `P` of degree `r`, the matrix `MatrixFactorization.srcMat P r` of the
basis `1, y, …, y^(r-2), v` of `S[y]/(P)` and the matrix `MatrixFactorization.srcInv P r` are
inverse to each other, the permutation matrix `MatrixFactorization.tgtMat κ r` of the basis
`y, …, y^(r-1), 1` is inverse to its transpose, and all of them have homogeneous entries for the
degrees `s + 2 i` of the powers `yⁱ`, when the coefficients of `P` are homogeneous.
-/

open Polynomial

namespace MatrixFactorization

variable {κ : Type} {r : ℕ}

/-- (I1) The matrix of the basis `1, y, …, y^(r-2), v`, times its claimed inverse, is the unit
matrix. -/
theorem srcMat_mul_srcInv {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic) (hr : P.natDegree = r) :
    srcMat P r * srcInv P r = 1 := by
  have hc : P.coeff r = 1 := hr ▸ hP.coeff_natDegree
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hk : (k : ℕ) + 1 = r
  · by_cases hi : (i : ℕ) + 1 = r
    · have hik : i = k := Fin.ext (by omega)
      rw [if_pos hik, Finset.sum_eq_single k]
      · rw [srcMat_apply, srcInv_apply, if_pos hk, if_pos hk, if_pos hk, hi, hc, one_mul]
      · intro j _ hjk
        have hj : (j : ℕ) + 1 ≠ r := fun h => hjk (Fin.ext (by omega))
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [srcMat_apply, if_neg hj, if_neg hij, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ k) h
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      rw [if_neg hik, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Finset.sum_eq_single_of_mem i (Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩)]
      · simp [srcMat_apply, srcInv_apply, hk, hi]
      · intro j hj hji
        have hjk : (j : ℕ) + 1 ≠ r := fun h =>
          (Finset.mem_erase.1 hj).1 (Fin.ext (by omega))
        rw [srcMat_apply, if_neg hjk, if_neg (Ne.symm hji), zero_mul]
  · rw [Finset.sum_eq_single k]
    · rw [srcMat_apply, srcInv_apply, if_neg hk, if_neg hk, if_pos rfl, mul_one]
    · intro j _ hjk
      rw [srcInv_apply, if_neg hk, if_neg hjk, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h

/-- (I1) The claimed inverse, times the matrix of the basis `1, y, …, y^(r-2), v`, is the unit
matrix. -/
theorem srcInv_mul_srcMat {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic) (hr : P.natDegree = r) :
    srcInv P r * srcMat P r = 1 :=
  mul_eq_one_comm.1 (srcMat_mul_srcInv hP hr)

/-- The row in which the column `j` of the permutation matrix `tgtMat κ r` has its entry `1`:
the next one, and the first for the last column. -/
def tgtRow (j : Fin r) : Fin r :=
  if h : (j : ℕ) + 1 = r then ⟨0, j.pos⟩ else ⟨(j : ℕ) + 1, lt_of_le_of_ne j.isLt h⟩

/-- The entries of the permutation matrix `tgtMat κ r`. -/
theorem tgtMat_apply_eq_ite (i j : Fin r) :
    tgtMat κ r i j = if i = tgtRow j then (1 : MvPolynomial κ ℚ) else 0 := by
  rw [tgtMat_apply, tgtRow]
  by_cases h : (j : ℕ) + 1 = r
  · rw [if_pos h, dif_pos h]
    by_cases hi : (i : ℕ) = 0
    · rw [if_pos hi, if_pos (Fin.ext hi)]
    · rw [if_neg hi, if_neg fun h' => hi (congrArg Fin.val h')]
  · rw [if_neg h, dif_neg h]
    by_cases hi : (i : ℕ) = (j : ℕ) + 1
    · rw [if_pos hi, if_pos (Fin.ext hi)]
    · rw [if_neg hi, if_neg fun h' => hi (congrArg Fin.val h')]

/-- The rows of the entries `1` of the permutation matrix are distinct. -/
theorem tgtRow_injective : Function.Injective (tgtRow (r := r)) := by
  intro j k h
  unfold tgtRow at h
  split_ifs at h with hj hk hk
  · exact Fin.ext (by omega)
  · exact absurd (congrArg Fin.val h) (by simp)
  · exact absurd (congrArg Fin.val h) (by simp)
  · exact Fin.ext (by simpa using congrArg Fin.val h)

/-- Every row of the permutation matrix has an entry `1`. -/
theorem tgtRow_surjective : Function.Surjective (tgtRow (r := r)) :=
  Finite.injective_iff_surjective.1 tgtRow_injective

/-- (I2) The permutation matrix of the basis `y, …, y^(r-1), 1`, times its transpose, is the
unit matrix. -/
theorem tgtMat_mul_transpose (r : ℕ) : tgtMat κ r * (tgtMat κ r).transpose = 1 := by
  ext i k
  obtain ⟨j, rfl⟩ := tgtRow_surjective i
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single j]
  · rw [Matrix.transpose_apply, tgtMat_apply_eq_ite, tgtMat_apply_eq_ite, if_pos rfl, one_mul]
    by_cases h : k = tgtRow j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  · intro j' _ hj'
    rw [tgtMat_apply_eq_ite, if_neg fun h => hj' (tgtRow_injective h).symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- (I2) The transpose of the permutation matrix of the basis `y, …, y^(r-1), 1`, times the
matrix, is the unit matrix. -/
theorem transpose_tgtMat_mul (r : ℕ) : (tgtMat κ r).transpose * tgtMat κ r = 1 :=
  mul_eq_one_comm.1 (tgtMat_mul_transpose r)

/-- (I5) The matrix of the basis `1, y, …, y^(r-2), v` has homogeneous entries, when `yⁱ` has
the degree `s + 2 i` both as an element of the first basis and of the second. -/
theorem hasDegree_srcMat {P : (MvPolynomial κ ℚ)[X]} (_hP : P.Monic) (hr : P.natDegree = r)
    (hh : IsHomPoly P (2 * P.natDegree)) {deg : Fin r → ℤ} {s : ℤ}
    (hdeg : ∀ i, deg i = s + 2 * ((i : ℕ) : ℤ)) (i j : Fin r) :
    HasDegree (srcMat P r i j) (deg j - deg i) := by
  rw [srcMat_apply]
  split_ifs with hj hij
  · refine (hh ((i : ℕ) + 1)).congr ?_
    have hrj : (r : ℤ) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hj.symm
    rw [hdeg, hdeg, hr, hrj]
    push_cast
    ring
  · rw [hij, sub_self]
    exact HasDegree.one
  · exact HasDegree.zero _

/-- (I5) The inverse of the matrix of the basis `1, y, …, y^(r-2), v` has homogeneous
entries. -/
theorem hasDegree_srcInv {P : (MvPolynomial κ ℚ)[X]} (_hP : P.Monic) (hr : P.natDegree = r)
    (hh : IsHomPoly P (2 * P.natDegree)) {deg : Fin r → ℤ} {s : ℤ}
    (hdeg : ∀ i, deg i = s + 2 * ((i : ℕ) : ℤ)) (i j : Fin r) :
    HasDegree (srcInv P r i j) (deg j - deg i) := by
  rw [srcInv_apply]
  split_ifs with hj hi hij
  · rw [show i = j from Fin.ext (by omega), sub_self]
    exact HasDegree.one
  · refine (hh ((i : ℕ) + 1)).neg.congr ?_
    have hrj : (r : ℤ) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hj.symm
    rw [hdeg, hdeg, hr, hrj]
    push_cast
    ring
  · rw [hij, sub_self]
    exact HasDegree.one
  · exact HasDegree.zero _

/-- (I5) The permutation matrix of the basis `y, …, y^(r-1), 1` has homogeneous entries, from
the degrees `tgtDeg s r` of that basis to the degrees `s + 2 i` of the powers `yⁱ`. -/
theorem hasDegree_tgtMat {deg : Fin r → ℤ} {s : ℤ} (hdeg : ∀ i, deg i = s + 2 * ((i : ℕ) : ℤ))
    (i j : Fin r) : HasDegree (tgtMat κ r i j) (tgtDeg s r j - deg i) := by
  rw [tgtMat_apply, tgtDeg]
  split_ifs with hj hi hi
  · rw [hdeg, hi, Nat.cast_zero, mul_zero, add_zero, sub_self]
    exact HasDegree.one
  · exact HasDegree.zero _
  · refine HasDegree.one.congr ?_
    rw [hdeg, hi]
    push_cast
    ring
  · exact HasDegree.zero _

/-- (I5) The inverse of the permutation matrix `tgtMat κ r`, its transpose, has homogeneous
entries for the opposite degrees. -/
theorem hasDegree_transpose_tgtMat {deg : Fin r → ℤ} {s : ℤ}
    (hdeg : ∀ i, deg i = s + 2 * ((i : ℕ) : ℤ)) (j i : Fin r) :
    HasDegree ((tgtMat κ r).transpose j i) (deg i - tgtDeg s r j) := by
  rw [Matrix.transpose_apply, tgtMat_apply, tgtDeg]
  split_ifs with hj hi hi
  · rw [hdeg, hi, Nat.cast_zero, mul_zero, add_zero, sub_self]
    exact HasDegree.one
  · exact HasDegree.zero _
  · refine HasDegree.one.congr ?_
    rw [hdeg, hi]
    push_cast
    ring
  · exact HasDegree.zero _

end MatrixFactorization
