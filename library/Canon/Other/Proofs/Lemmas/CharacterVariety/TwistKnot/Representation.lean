import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Riley
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Triangular representations of the group of a twist knot

With `w = y x⁻¹ y⁻¹ x` and `u` the same word read backwards, the relation `w ^ n x = y w ^ n`
holds for `x = (m 1; 0 m⁻¹)` and `y = (m 0; z m⁻¹)` exactly at a root of the Riley polynomial;
there the first basis vector is an eigenvector of the longitude `u ^ n w ^ n`, of eigenvalue
`l` with `l (m - m⁻¹ + z m⁻¹) = -(m⁻¹ - m + m z)`.
-/

noncomputable section

open Matrix Polynomial
open Polynomial.Chebyshev (S)
open scoped MatrixGroups

namespace Canon.CharacterVariety.TwistKnot

/-- The word `y x⁻¹ y⁻¹ x` of the presentation of a twist knot group. -/
def word {G : Type*} [Group G] (x y : G) : G := y * x⁻¹ * y⁻¹ * x

/-- The longitude of a twist knot group: the `n`-th powers of the word backwards and forwards. -/
def longitude {G : Type*} [Group G] (n : ℤ) (x y : G) : G := word y x ^ n * word x y ^ n

/-- A homomorphism commutes with the word. -/
theorem map_word {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (word x y) = word (f x) (f y) := by
  simp [word]

/-- A homomorphism commutes with the longitude. -/
theorem map_longitude {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℤ) (x y : G) :
    f (longitude n x y) = longitude n (f x) (f y) := by
  simp [longitude, map_word, map_zpow]

/-- The powers of a matrix of determinant one, by Chebyshev polynomials of its trace. -/
theorem coe_zpow_eq {R : Type*} [CommRing R] (W : SL(2, R)) (k : ℤ) :
    (W ^ k).1 =
      (S R (k - 1)).eval W.1.trace • W.1 - (S R (k - 2)).eval W.1.trace • 1 := by
  have hd := W.2
  rw [det_fin_two] at hd
  have hsq : W.1 * W.1 = W.1.trace • W.1 - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> grind
  have hinv : (W⁻¹).1 = W.1.trace • 1 - W.1 := by
    rw [SpecialLinearGroup.coe_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := congrArg (Polynomial.eval W.1.trace) (Polynomial.Chebyshev.S_add_two R ((k : ℤ) - 2))
    rw [eval_sub, eval_mul, eval_X, sub_add_cancel,
      show (k : ℤ) - 2 + 1 = k - 1 by ring] at h1
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ih, sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, hsq, show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 - 2 = k - 1 by ring, h1]
    module
  | pred k ih =>
    have h1 := congrArg (Polynomial.eval W.1.trace)
      (Polynomial.Chebyshev.S_sub_two R (-(k : ℤ) - 1))
    rw [eval_sub, eval_mul, eval_X,
      show -(k : ℤ) - 1 - 2 = -k - 3 by ring, show -(k : ℤ) - 1 - 1 = -k - 2 by ring] at h1
    rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ih, hinv, Matrix.mul_sub, Matrix.mul_smul,
      mul_one, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hsq,
      show -(k : ℤ) - 1 - 1 = -k - 2 by ring, show -(k : ℤ) - 1 - 2 = -k - 3 by ring, h1]
    module

variable {K : Type*} [Field K] {n : ℤ} {m z : K}

/-- The identity behind the value of the longitude on the Riley curve. -/
theorem sq_mul_eq_neg_one (hm : m ≠ 0) (h : riley n (m ^ 2 + m⁻¹ ^ 2) z = 0) :
    (S K (n - 1)).eval (2 + z * (z + (m ^ 2 + m⁻¹ ^ 2) - 2)) ^ 2 *
      ((m - m⁻¹ + z * m⁻¹) * ((m - m⁻¹) * ((1 - z) ^ 2 + m ^ 2 * z -
        (m ^ 2 + m⁻¹ ^ 2 - 1 + z)) + (m - m⁻¹ + z * m⁻¹) * z)) = -1 := by
  have hsq := congrArg (Polynomial.eval (2 + z * (z + (m ^ 2 + m⁻¹ ^ 2) - 2)))
    (Polynomial.Chebyshev.S_sq_add_S_sq K (n - 2))
  rw [show n - 2 + 1 = n - 1 by ring] at hsq
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one] at hsq
  rw [riley, sub_eq_zero] at h
  rw [← h] at hsq
  generalize (S K (n - 1)).eval (2 + z * (z + (m ^ 2 + m⁻¹ ^ 2) - 2)) = a at hsq ⊢
  field_simp at hsq ⊢
  linear_combination -hsq

/-- On the Riley curve the off-diagonal entry of the reversed word does not vanish. -/
theorem offDiag_ne_zero (hm : m ≠ 0) (h : riley n (m ^ 2 + m⁻¹ ^ 2) z = 0) :
    m - m⁻¹ + z * m⁻¹ ≠ 0 := fun h0 => by
  simpa [h0] using sq_mul_eq_neg_one hm h

variable {A B : SL(2, K)} (hm : m ≠ 0) (hA : A.1 = !![m, 1; 0, m⁻¹])
  (hB : B.1 = !![m, 0; z, m⁻¹])

include hm hA hB in
/-- The two words, as matrices. -/
theorem coe_word :
    (word A B).1 = !![1 + z * m ^ 2, m⁻¹ - m + m * z; z * (m⁻¹ - m + m * z),
        z * m⁻¹ ^ 2 + (1 - z) ^ 2] ∧
      (word B A).1 = !![(1 - z) ^ 2 + m ^ 2 * z, m - m⁻¹ + z * m⁻¹;
        z * (m - m⁻¹ + z * m⁻¹), z * m⁻¹ ^ 2 + 1] ∧
      (word A B).1.trace = 2 + z * (z + (m ^ 2 + m⁻¹ ^ 2) - 2) ∧
      (word B A).1.trace = 2 + z * (z + (m ^ 2 + m⁻¹ ^ 2) - 2) := by
  have h1 : (word A B).1 = !![1 + z * m ^ 2, m⁻¹ - m + m * z; z * (m⁻¹ - m + m * z),
      z * m⁻¹ ^ 2 + (1 - z) ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [word, hA, hB, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] <;>
      field_simp <;> ring
  have h2 : (word B A).1 = !![(1 - z) ^ 2 + m ^ 2 * z, m - m⁻¹ + z * m⁻¹;
      z * (m - m⁻¹ + z * m⁻¹), z * m⁻¹ ^ 2 + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [word, hA, hB, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] <;>
      field_simp <;> ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, trace_fin_two]; simp; ring
  · rw [h2, trace_fin_two]; simp; ring

include hm hA hB in
/-- The Riley polynomial is the upper right entry of the relation. -/
theorem relation_apply_zero_one :
    (word A B ^ n * A).1 0 1 - (B * word A B ^ n).1 0 1 = riley n (m ^ 2 + m⁻¹ ^ 2) z := by
  obtain ⟨h1, -, ht, -⟩ := coe_word hm hA hB
  simp only [SpecialLinearGroup.coe_mul, coe_zpow_eq, ht]
  simp [h1, hA, hB, riley, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

include hm hA hB in
/-- At a root of the Riley polynomial the two matrices satisfy the relation. -/
theorem relation_of_riley (h : riley n (m ^ 2 + m⁻¹ ^ 2) z = 0) :
    word A B ^ n * A = B * word A B ^ n := by
  obtain ⟨h1, -, ht, -⟩ := coe_word hm hA hB
  rw [riley, sub_eq_zero] at h
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, coe_zpow_eq, ht, ← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h1, hA, hB, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

include hm hA hB in
/-- On the Riley curve the first basis vector is an eigenvector of the longitude, and its
eigenvalue is given by a linear equation. -/
theorem exists_longitude_mulVec (h : riley n (m ^ 2 + m⁻¹ ^ 2) z = 0) :
    ∃ l : K, (longitude n A B).1 *ᵥ ![1, 0] = l • ![1, 0] ∧
      l * (m - m⁻¹ + z * m⁻¹) = -(m⁻¹ - m + m * z) := by
  have hkey := sq_mul_eq_neg_one hm h
  obtain ⟨h1, h2, ht, ht'⟩ := coe_word hm hA hB
  rw [riley, sub_eq_zero] at h
  set a := (S K (n - 1)).eval (2 + z * (z + (m ^ 2 + m⁻¹ ^ 2) - 2)) with ha
  refine ⟨a ^ 2 * ((m⁻¹ - m + m * z) * ((m - m⁻¹) * ((1 - z) ^ 2 + m ^ 2 * z -
      (m ^ 2 + m⁻¹ ^ 2 - 1 + z)) + (m - m⁻¹ + z * m⁻¹) * z)), ?_,
    by linear_combination (m⁻¹ - m + m * z) * hkey⟩
  simp only [longitude, SpecialLinearGroup.coe_mul, coe_zpow_eq, ht, ht', ← h, ← ha]
  rw [← mulVec_mulVec]
  ext i
  fin_cases i <;> simp [h1, h2, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

end Canon.CharacterVariety.TwistKnot

end
