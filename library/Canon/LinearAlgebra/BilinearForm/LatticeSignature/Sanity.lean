/-
Tests for the signature of an integral bilinear form.
-/
import Canon.LinearAlgebra.BilinearForm.LatticeSignature
import Canon.LinearAlgebra.Matrix.Inertia.Sanity
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Inertia.CartanE8
import Mathlib.Analysis.Matrix.PosDef

/-!
# Tests for the signature of a symmetric unimodular form

* The choice of the basis is harmless (Sylvester's law of inertia): the signature of a symmetric
  form is the signature of its Gram matrix in every basis, and so it is the number of positive
  eigenvalues minus the number of negative eigenvalues of that matrix, which is the source's
  definition.
* Values: the zero form has signature `0`; the forms `(1)` and `(-1)` have signatures `1` and
  `-1`, and `(0)`, `(2)`, `(-3)` have signatures `0`, `1`, `-1`; a diagonal form has the sum of
  the signs of its entries, so `ℓ (1) ⊕ m (-1)` has signature `ℓ - m`; the hyperbolic plane is
  symmetric, of determinant `-1`, with signature `0`; the form `E₈` is symmetric, of determinant
  `1`, with signature `8`.
* Properties: the signature of `-B` is the opposite; its absolute value is at most the rank; for
  a symmetric form with non-zero determinant, in particular a unimodular one, it has the parity
  of the rank; isometric forms have the same signature; it is additive under orthogonal sums; a
  symmetric form is positive definite exactly when its signature is its rank.
-/

namespace LinearMap.BilinForm.LatticeSignatureSanity

open Matrix Module

variable {V : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]

/-- The choice of the basis is harmless (Sylvester's law of inertia): the signature of a
symmetric form is the signature of its Gram matrix in every basis. -/
theorem latticeSignature_eq_signature_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ V) {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    B.latticeSignature =
      ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).signature :=
  signature_map_toMatrix_eq _ b hB

/-- The source's form: for a symmetric form and any basis, the signature is the number of
positive eigenvalues minus the number of negative eigenvalues of the Gram matrix, the eigenvalues
being those of the spectral decomposition of the real symmetric matrix, listed with
multiplicity. -/
theorem latticeSignature_eq_card_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ V) {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    B.latticeSignature =
      (Fintype.card {i // 0 < (isHermitian_map_toMatrix b hB).eigenvalues i} : ℤ) -
        Fintype.card {i // (isHermitian_map_toMatrix b hB).eigenvalues i < 0} := by
  rw [latticeSignature_eq_signature_toMatrix b hB, Matrix.signature,
    posInertia_eq_card_of_isHermitian (isHermitian_map_toMatrix b hB),
    negInertia_eq_card_of_isHermitian (isHermitian_map_toMatrix b hB)]

/-- Value: the form on `ι → ℤ` with a symmetric Gram matrix `M` in the standard basis has the
signature of `M`. -/
theorem latticeSignature_toBilin' {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) :
    (Matrix.toBilin' M).latticeSignature = (M.map (Int.cast : ℤ → ℝ)).signature := by
  rw [latticeSignature_eq_signature_toMatrix (Pi.basisFun ℤ ι) (isSymm_toBilin' hM),
    LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']

/-- Value: the zero form has signature `0`. -/
theorem latticeSignature_zero : (0 : LinearMap.BilinForm ℤ V).latticeSignature = 0 := by
  unfold latticeSignature
  rw [map_zero]
  have h : (0 : Matrix (Module.Free.ChooseBasisIndex ℤ V) (Module.Free.ChooseBasisIndex ℤ V) ℤ).map
      (Int.cast : ℤ → ℝ) = Matrix.diagonal fun _ => (0 : ℝ) := by
    ext i j
    simp
  rw [h, signature_diagonal]
  simp

/-- Value: a diagonal form has the sum of the signs of its diagonal entries as signature. -/
theorem latticeSignature_toBilin'_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℤ) :
    (Matrix.toBilin' (Matrix.diagonal d)).latticeSignature = ∑ i, Int.sign (d i) := by
  rw [latticeSignature_toBilin' (Matrix.isSymm_diagonal d)]
  have h : (Matrix.diagonal d).map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun i => (d i : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h, signature_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (d i) 0 with h | h | h
  · have h' : ((d i : ℤ) : ℝ) < 0 := by exact_mod_cast h
    rw [sign_neg h', Int.sign_eq_neg_one_of_neg h]; rfl
  · rw [h]; simp
  · have h' : (0 : ℝ) < ((d i : ℤ) : ℝ) := by exact_mod_cast h
    rw [sign_pos h', Int.sign_eq_one_of_pos h]; rfl

/-- Value: the form `(1)` on `ℤ` has signature `1` and the form `(-1)` has signature `-1`. -/
theorem latticeSignature_one_and_neg_one :
    (Matrix.toBilin' (Matrix.diagonal ![(1 : ℤ)])).latticeSignature = 1 ∧
      (Matrix.toBilin' (Matrix.diagonal ![(-1 : ℤ)])).latticeSignature = -1 := by
  constructor <;> rw [latticeSignature_toBilin'_diagonal] <;> simp

/-- Value: on `ℤ` the forms `(0)`, `(2)` and `(-3)` have signatures `0`, `1` and `-1`: the
signature of a form of rank one is the sign of its value on a generator, not that value. -/
theorem latticeSignature_rank_one :
    (Matrix.toBilin' (Matrix.diagonal ![(0 : ℤ)])).latticeSignature = 0 ∧
      (Matrix.toBilin' (Matrix.diagonal ![(2 : ℤ)])).latticeSignature = 1 ∧
      (Matrix.toBilin' (Matrix.diagonal ![(-3 : ℤ)])).latticeSignature = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [latticeSignature_toBilin'_diagonal] <;> simp

/-- Value: the odd indefinite form `ℓ (1) ⊕ m (-1)` has signature `ℓ - m`. -/
theorem latticeSignature_one_neg_one (l m : ℕ) :
    (Matrix.toBilin' (Matrix.diagonal (Sum.elim (fun _ : Fin l => (1 : ℤ))
      fun _ : Fin m => (-1 : ℤ)))).latticeSignature = (l : ℤ) - m := by
  rw [latticeSignature_toBilin'_diagonal, Fintype.sum_sum_type]
  simp [sub_eq_add_neg]

/-- Example: the hyperbolic plane, with Gram matrix `(0 1; 1 0)` in the standard basis of `ℤ²`,
is symmetric and unimodular, its Gram matrix has determinant `-1`, and its signature is `0`. -/
theorem latticeSignature_hyperbolic :
    (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0]).IsSymm ∧
      (LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin 2))
        (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0])).det = -1 ∧
      (Matrix.toBilin' !![(0 : ℤ), 1; 1, 0]).latticeSignature = 0 := by
  have hM : (!![(0 : ℤ), 1; 1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨isSymm_toBilin' hM, ?_, ?_⟩
  · rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
      Matrix.det_fin_two_of]
    norm_num
  rw [latticeSignature_toBilin' hM]
  have hH : ((!![(0 : ℤ), 1; 1, 0]).map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hd : ((!![(0 : ℤ), 1; 1, 0]).map (Int.cast : ℤ → ℝ)).det < 0 := by
    rw [← Int.cast_det, Matrix.det_fin_two_of]
    norm_num
  obtain ⟨hp, hn⟩ := posInertia_negInertia_of_card_two_of_det_neg hH (Fintype.card_fin 2) hd
  unfold Matrix.signature
  rw [hp, hn]
  rfl

/-- Example: the form `E₈` on `ℤ⁸`, with Gram matrix Mathlib's Cartan matrix `CartanMatrix.E₈` in
the standard basis, is symmetric and unimodular, its Gram matrix has determinant `1`, and its
signature is `8`. -/
theorem latticeSignature_E₈ :
    (Matrix.toBilin' CartanMatrix.E₈).IsSymm ∧
      (LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin 8))
        (Matrix.toBilin' CartanMatrix.E₈)).det = 1 ∧
      (Matrix.toBilin' CartanMatrix.E₈).latticeSignature = 8 := by
  refine ⟨isSymm_toBilin' CartanMatrix.E₈_isSymm, ?_, ?_⟩
  · rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
      CartanMatrix.E₈_det]
  · rw [latticeSignature_toBilin' CartanMatrix.E₈_isSymm, CartanMatrix.signature_map_E₈]

/-- Property: changing the sign of the form changes the sign of the signature. -/
theorem latticeSignature_neg (B : LinearMap.BilinForm ℤ V) :
    (-B).latticeSignature = -B.latticeSignature := by
  unfold latticeSignature
  rw [map_neg, ← signature_neg]
  congr 1
  ext i j
  simp

/-- Property: the absolute value of the signature is at most the rank. -/
theorem abs_latticeSignature_le_finrank (B : LinearMap.BilinForm ℤ V) :
    |B.latticeSignature| ≤ Module.finrank ℤ V := by
  unfold latticeSignature Matrix.signature
  have h := posInertia_add_negInertia_le
    ((LinearMap.BilinForm.toMatrix (Module.Free.chooseBasis ℤ V) B).map (Int.cast : ℤ → ℝ))
  rw [Module.finrank_eq_card_chooseBasisIndex, abs_le]
  constructor <;> omega

/-- Property: for a symmetric form whose Gram matrix has non-zero determinant, in particular for
a unimodular one, the signature has the parity of the rank. -/
theorem latticeSignature_emod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm)
    (hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0) :
    B.latticeSignature % 2 = (Module.finrank ℤ V : ℤ) % 2 := by
  have hH := isHermitian_map_toMatrix b hB
  rw [latticeSignature_eq_signature_toMatrix b hB, Matrix.signature,
    posInertia_eq_card_of_isHermitian hH, negInertia_eq_card_of_isHermitian hH,
    Module.finrank_eq_card_basis b]
  have hne : ∀ i, hH.eigenvalues i ≠ 0 := by
    intro i hi
    have hd : ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [hH.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [← Int.cast_det] at hd
    exact hdet (by exact_mod_cast hd)
  have hcard : Fintype.card {i // 0 < hH.eigenvalues i} +
      Fintype.card {i // hH.eigenvalues i < 0} = Fintype.card ι := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (hH.eigenvalues i) 0 with h | h | h
      · exact Or.inr h
      · exact absurd h (hne i)
      · exact Or.inl h
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact lt_asymm h1 h2
  omega

/-- Property: isometric symmetric forms have the same signature. -/
theorem latticeSignature_eq_of_isometry {W : Type*} [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] {B : LinearMap.BilinForm ℤ V} {B' : LinearMap.BilinForm ℤ W}
    (hB : B.IsSymm) (f : V ≃ₗ[ℤ] W) (hf : ∀ v w, B' (f v) (f w) = B v w) :
    B'.latticeSignature = B.latticeSignature := by
  classical
  have hB' : B'.IsSymm := by
    refine ⟨fun x y => ?_⟩
    have h := hB.eq (f.symm x) (f.symm y)
    rw [← hf, ← hf] at h
    simpa using h
  let c := Module.Free.chooseBasis ℤ V
  rw [latticeSignature_eq_signature_toMatrix c hB,
    latticeSignature_eq_signature_toMatrix (c.map f) hB']
  congr 2
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, hf]

/-- Property: the signature is additive under orthogonal sums: the form with Gram matrix the
block diagonal matrix of two symmetric matrices has the sum of their signatures. -/
theorem latticeSignature_fromBlocks {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℤ} {D : Matrix n n ℤ} (hA : A.IsSymm) (hD : D.IsSymm) :
    (Matrix.toBilin' (Matrix.fromBlocks A 0 0 D)).latticeSignature =
      (Matrix.toBilin' A).latticeSignature + (Matrix.toBilin' D).latticeSignature := by
  have hAD : (Matrix.fromBlocks A 0 0 D).IsSymm :=
    Matrix.IsSymm.fromBlocks hA (by simp) hD
  rw [latticeSignature_toBilin' hAD, latticeSignature_toBilin' hA, latticeSignature_toBilin' hD]
  have hmap : (Matrix.fromBlocks A 0 0 D).map (Int.cast : ℤ → ℝ) =
      Matrix.fromBlocks (A.map (Int.cast : ℤ → ℝ)) 0 0 (D.map (Int.cast : ℤ → ℝ)) := by
    rw [Matrix.fromBlocks_map]
    simp
  rw [hmap]
  unfold Matrix.signature
  rw [posInertia_fromBlocks_zero, negInertia_fromBlocks_zero]
  push_cast
  ring

/-- Property: a symmetric form is definite exactly when the absolute value of its signature is
its rank: its Gram matrix in a basis is positive definite exactly when the signature is the rank,
and negative definite exactly when the signature is minus the rank. -/
theorem latticeSignature_eq_finrank_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    (B.latticeSignature = Module.finrank ℤ V ↔
      ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).PosDef) ∧
    (B.latticeSignature = -(Module.finrank ℤ V : ℤ) ↔
      (-(LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).PosDef) := by
  rw [latticeSignature_eq_signature_toMatrix b hB, Module.finrank_eq_card_basis b]
  exact Matrix.InertiaSanity.signature_eq_card_iff_posDef (isHermitian_map_toMatrix b hB)

end LinearMap.BilinForm.LatticeSignatureSanity
