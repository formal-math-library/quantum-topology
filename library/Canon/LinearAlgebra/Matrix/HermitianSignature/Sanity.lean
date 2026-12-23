/-
Tests for the signature of a hermitian matrix.
-/
import Canon.LinearAlgebra.Matrix.HermitianSignature
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.LevineTristram.Realification
import Canon.Knot.CassonGordonSignature
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tests for the signature of a hermitian matrix

* It is the number of positive minus the number of negative eigenvalues, at most the size in
  absolute value and of its parity when the matrix is nonsingular.
* Sylvester's law, additivity on blocks, the sign under negation, invariance under positive
  factors, agreement with the signature of real symmetric matrices and with the count used for
  Casson–Gordon invariants.
* Values: `diag (2, 3, -1, 0)` has `1`, the matrix with rows `2, i` and `-i, 2` has `2`, a
  `2 × 2` matrix with negative determinant has `0`, the zero matrix has `0`.
-/

namespace Matrix

open Complex ComplexConjugate

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The signature counts positive and negative eigenvalues. -/
theorem hermitianSignature_eq_card_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.hermitianSignature = (Fintype.card {i // 0 < hA.eigenvalues i} : ℤ) -
      Fintype.card {i // hA.eigenvalues i < 0} := by
  have h := signature_realification_eq_roots hA
  rw [signature_realification hA] at h
  simp only [hermitianSignature]
  linarith

/-- The signature is half that of the realification. -/
theorem two_mul_hermitianSignature {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    2 * A.hermitianSignature = A.realification.signature := by
  rw [hermitianSignature_eq_card_eigenvalues hA, signature_realification hA]

/-- **Sylvester's law of inertia.** -/
theorem hermitianSignature_congr {A : Matrix n n ℂ} (hA : A.IsHermitian) {P : Matrix n n ℂ}
    (hP : IsUnit P.det) : (Pᴴ * A * P).hermitianSignature = A.hermitianSignature := by
  have h := signature_realification_congr hA hP
  rw [← two_mul_hermitianSignature (isHermitian_conjTranspose_mul_mul P hA),
    ← two_mul_hermitianSignature hA] at h
  linarith

/-- A positive factor keeps the signature. -/
theorem hermitianSignature_smul_pos {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • A).hermitianSignature = A.hermitianSignature := by
  have hP : IsUnit ((Real.sqrt c : ℂ) • (1 : Matrix n n ℂ)).det := by
    simp [(Real.sqrt_pos.2 hc).ne']
  have e : ((Real.sqrt c : ℂ) • (1 : Matrix n n ℂ))ᴴ * A * ((Real.sqrt c : ℂ) • 1) =
      (c : ℂ) • A := by
    simp [conjTranspose_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  rw [← e, hermitianSignature_congr hA hP]

/-- The negative matrix has the negative signature. -/
theorem hermitianSignature_neg {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (-A).hermitianSignature = -A.hermitianSignature := by
  have h := two_mul_hermitianSignature hA.neg
  rw [realification_neg, signature_neg, ← two_mul_hermitianSignature hA] at h
  linarith

/-- The signature adds up on blocks. -/
theorem hermitianSignature_fromBlocks_zero {A : Matrix m m ℂ} {D : Matrix n n ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (fromBlocks A 0 0 D).hermitianSignature = A.hermitianSignature + D.hermitianSignature := by
  have h := two_mul_hermitianSignature (hA.fromBlocks (conjTranspose_zero) hD)
  rw [signature_realification_fromBlocks_zero, ← two_mul_hermitianSignature hA,
    ← two_mul_hermitianSignature hD] at h
  linarith

/-- The count agrees with the one used for Casson–Gordon invariants. -/
theorem hermitianSignature_eq_cassonGordon {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    A.hermitianSignature = Knot.IsCassonGordonSignature.hermitianSignature A := rfl

/-- The signature of a diagonal matrix counts the signs of its real entries. -/
theorem hermitianSignature_diagonal (d : n → ℝ) :
    (diagonal fun i => (d i : ℂ)).hermitianSignature =
      ((Finset.univ.filter fun i => 0 < d i).card : ℤ) -
        (Finset.univ.filter fun i => d i < 0).card := by
  have h : (diagonal fun i => (d i : ℂ)).charpoly.roots =
      Finset.univ.val.map fun i => (d i : ℂ) := by
    rw [charpoly_diagonal, Finset.prod_eq_multiset_prod,
      ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => (d i : ℂ)),
      Multiset.map_map]
    rfl
  simp only [hermitianSignature, h, Multiset.filter_map, Multiset.card_map, Function.comp_def,
    Complex.ofReal_re]
  rfl

/-- On real symmetric matrices it is their signature. -/
theorem hermitianSignature_map_ofReal {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (B.map ((↑·) : ℝ → ℂ)).hermitianSignature = B.signature := by
  have h : (B.map ((↑·) : ℝ → ℂ)).charpoly.roots =
      Finset.univ.val.map fun i => (hB.eigenvalues i : ℂ) := by
    rw [show B.map ((↑·) : ℝ → ℂ) = B.map Complex.ofRealHom from rfl, charpoly_map,
      hB.charpoly_eq, Polynomial.map_prod, Finset.prod_eq_multiset_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [← Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i => (hB.eigenvalues i : ℂ)), Multiset.map_map]
    rfl
  rw [hermitianSignature, signature, posInertia_eq_card_of_isHermitian hB,
    negInertia_eq_card_of_isHermitian hB, h, Fintype.card_subtype, Fintype.card_subtype]
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, Complex.ofReal_re]
  rfl

/-- The value on `diag (2, 3, -1, 0)` is `1`: the eigenvalue `0` does not count. -/
theorem hermitianSignature_diagonal_value :
    (diagonal fun i => ((![2, 3, -1, 0] : Fin 4 → ℝ) i : ℂ)).hermitianSignature = 1 := by
  rw [hermitianSignature_diagonal]
  simp only [Finset.card_filter, Fin.sum_univ_four]
  simp [Matrix.cons_val]
  norm_num

/-- The zero matrix has signature `0`. -/
theorem hermitianSignature_zero : (0 : Matrix n n ℂ).hermitianSignature = 0 := by
  have h := hermitianSignature_diagonal (n := n) fun _ => 0
  simpa using h

/-- A hermitian `2 × 2` matrix with negative determinant has signature `0`. -/
theorem hermitianSignature_two_of_det_neg {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (h : A.det.re < 0) : A.hermitianSignature = 0 := by
  rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two] at h
  replace h : hA.eigenvalues 0 * hA.eigenvalues 1 < 0 := by simpa using h
  rw [hermitianSignature_eq_card_eigenvalues hA, Fintype.card_subtype, Fintype.card_subtype]
  simp only [Finset.card_filter, Fin.sum_univ_two]
  rcases mul_neg_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [h0, h1, not_lt.2 h0.le, not_lt.2 h1.le]

/-- A hermitian matrix with entries that are not real: rows `2, i` and `-i, 2` give `2`, the
eigenvalues being `1` and `3`. -/
theorem hermitianSignature_nonreal :
    (!![2, I; -I, 2] : Matrix (Fin 2) (Fin 2) ℂ).hermitianSignature = 2 := by
  have hP : IsUnit (!![1, -I / 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det := by simp [det_fin_two]
  have hA : (!![2, I; -I, 2] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e : (!![1, -I / 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![2, I; -I, 2] *
      !![1, -I / 2; 0, 1] = diagonal fun i => ((![2, 3 / 2] : Fin 2 → ℝ) i : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, Complex.ext_iff,
        map_ofNat] <;> norm_num
  rw [← hermitianSignature_congr hA hP, e, hermitianSignature_diagonal]
  simp only [Finset.card_filter, Fin.sum_univ_two]
  norm_num

end Matrix
