/-
Homomorphisms of graded factorizations of finite rank from matrices with respect to the
homogeneous bases, and the matrix of the differential of a tensor product.
-/
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Functors
import Canon.MatrixFactorization.OfMatrix
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Matrices of maps of graded factorizations

For graded factorizations with finite homogeneous bases, a linear map is given by its matrix
with respect to the bases.  This file reads the conditions on a homomorphism (parity, degree,
compatibility with the differentials) on the matrix, computes the matrix of the differential of
a tensor product, and defines the diagonal homomorphisms between Koszul factorizations of rank
one.

## Main results

* `MatrixFactorization.isGradedMap_toLin`: a matrix with homogeneous entries in the right blocks
  gives a graded map.
* `MatrixFactorization.toLin_comp_eq_of_mul_eq`: a matrix that intertwines the matrices of two
  endomorphisms gives a map that intertwines the endomorphisms.
* `MatrixFactorization.GradedFactorization.toMatrix_tensor_d`: the matrix of the differential of
  a tensor product of graded factorizations.
* `MatrixFactorization.GradedFactorization.isoOfBasisMatrix`: the isomorphism given by two
  mutually inverse matrices.
* `MatrixFactorization.koszulHom`: the homomorphism `{a, b} → {a', b'}` that multiplies the two
  basis elements by `u` and by `v`.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

variable {ι : Type}

section Linear

variable {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] {G H : Type} [Fintype G] [DecidableEq G] [Fintype H]
  [DecidableEq H]

omit [DecidableEq H] in
/-- The linear map with the matrix `P` with respect to two bases is graded as soon as the
entries of `P` vanish outside the blocks allowed by the parities and are homogeneous of the
degrees prescribed by the degrees of the basis elements. -/
theorem isGradedMap_toLin (b : Module.Basis G (MvPolynomial ι ℚ) M) (pb : G → ZMod 2)
    (db : G → ℤ) (c : Module.Basis H (MvPolynomial ι ℚ) N) (pc : H → ZMod 2) (dc : H → ℤ)
    (P : Matrix H G (MvPolynomial ι ℚ)) (ε : ZMod 2) (k : ℤ)
    (hP : ∀ g h, (pc h ≠ pb g + ε → P h g = 0) ∧ HasDegree (P h g) (db g + k - dc h)) :
    IsGradedMap b pb db c pc dc (Matrix.toLin b c P) ε k := by
  intro g h
  have key : c.repr (Matrix.toLin b c P (b g)) h = P h g := by
    rw [← LinearMap.toMatrix_apply b c, LinearMap.toMatrix_toLin]
  rw [key]
  exact hP g h

/-- The linear map with the matrix `P` intertwines two endomorphisms as soon as `P` intertwines
their matrices. -/
theorem toLin_comp_eq_of_mul_eq (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (P : Matrix H G (MvPolynomial ι ℚ))
    (dM : M →ₗ[MvPolynomial ι ℚ] M) (dN : N →ₗ[MvPolynomial ι ℚ] N)
    (h : P * LinearMap.toMatrix b b dM = LinearMap.toMatrix c c dN * P) :
    Matrix.toLin b c P ∘ₗ dM = dN ∘ₗ Matrix.toLin b c P := by
  apply (LinearMap.toMatrix b c).injective
  rw [LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_comp b c c, LinearMap.toMatrix_toLin, h]

end Linear

namespace GradedFactorization

variable {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- The matrix of the parity operator is diagonal, with the signs of the parities of the basis
elements on the diagonal. -/
theorem toMatrix_sign (M : GradedFactorization ι n w) [Fintype M.Gen] [DecidableEq M.Gen] :
    LinearMap.toMatrix M.basis M.basis M.sign
      = Matrix.diagonal fun g => (paritySign (M.parity g) : MvPolynomial ι ℚ) := by
  ext h g
  rw [LinearMap.toMatrix_apply, repr_sign, Module.Basis.repr_self, Matrix.diagonal_apply,
    Finsupp.single_apply]
  by_cases hgh : g = h
  · subst hgh
    simp
  · simp [hgh, Ne.symm hgh]

/-- The matrix of the differential of a tensor product `M ⊗ N`, with respect to the tensor
product of the bases: the Kronecker product of the matrix of the differential of `M` with the
identity, plus the Kronecker product of the matrix of the parity operator of `M` with the
matrix of the differential of `N`. -/
theorem toMatrix_tensor_d (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    [Fintype M.Gen] [DecidableEq M.Gen] [Fintype N.Gen] [DecidableEq N.Gen] :
    LinearMap.toMatrix (M.basis.tensorProduct N.basis) (M.basis.tensorProduct N.basis)
        (M.tensor N).d
      = Matrix.kroneckerMap (· * ·) (LinearMap.toMatrix M.basis M.basis M.d)
          (1 : Matrix N.Gen N.Gen (MvPolynomial ι ℚ))
        + Matrix.kroneckerMap (· * ·)
          (Matrix.diagonal fun g => (paritySign (M.parity g) : MvPolynomial ι ℚ))
          (LinearMap.toMatrix N.basis N.basis N.d) := by
  show LinearMap.toMatrix _ _ (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d)
    = _
  rw [map_add, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map, LinearMap.toMatrix_id,
    toMatrix_sign]

/-- The isomorphism of graded factorizations with finite bases given by two mutually inverse
matrices, with respect to the bases, whose entries vanish outside the blocks allowed by the
parities and are homogeneous of the degrees prescribed by the degrees of the basis elements, the
first of which intertwines the matrices of the differentials. -/
noncomputable def isoOfBasisMatrix {M N : GradedFactorization ι n w} [Fintype M.Gen]
    [DecidableEq M.Gen] [Fintype N.Gen] [DecidableEq N.Gen]
    (P : Matrix N.Gen M.Gen (MvPolynomial ι ℚ)) (Q : Matrix M.Gen N.Gen (MvPolynomial ι ℚ))
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : ∀ g h, (N.parity h ≠ M.parity g → P h g = 0) ∧ HasDegree (P h g) (M.deg g - N.deg h))
    (hQ : ∀ h g, (M.parity g ≠ N.parity h → Q g h = 0) ∧ HasDegree (Q g h) (N.deg h - M.deg g))
    (hd : P * LinearMap.toMatrix M.basis M.basis M.d
      = LinearMap.toMatrix N.basis N.basis N.d * P) : M ≅ N where
  hom := ⟨Matrix.toLin M.basis N.basis P,
    isGradedMap_toLin _ _ _ _ _ _ P 0 0 (by simpa using hP),
    toLin_comp_eq_of_mul_eq _ _ P _ _ hd⟩
  inv := ⟨Matrix.toLin N.basis M.basis Q,
    isGradedMap_toLin _ _ _ _ _ _ Q 0 0 (by simpa using hQ),
    toLin_comp_eq_of_mul_eq _ _ Q _ _ (by
      calc Q * LinearMap.toMatrix N.basis N.basis N.d
          = Q * (LinearMap.toMatrix N.basis N.basis N.d * P) * Q := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one]
        _ = LinearMap.toMatrix M.basis M.basis M.d * Q := by
            rw [← hd, ← Matrix.mul_assoc, hQP, Matrix.one_mul])⟩
  hom_inv_id := Subtype.ext (by
    show Matrix.toLin N.basis M.basis Q ∘ₗ Matrix.toLin M.basis N.basis P = LinearMap.id
    rw [← Matrix.toLin_mul, hQP, Matrix.toLin_one])
  inv_hom_id := Subtype.ext (by
    show Matrix.toLin M.basis N.basis P ∘ₗ Matrix.toLin N.basis M.basis Q = LinearMap.id
    rw [← Matrix.toLin_mul, hPQ, Matrix.toLin_one])

end GradedFactorization

/-- The matrix of the differential of the tensor product of two Koszul factorizations of rank
one, the first with its potential rewritten and its grading shifted, in the basis `eᵢ ⊗ fⱼ`. -/
theorem toMatrix_koszul_tensor_koszul_d (n : ℕ) {a b a' b' w : MvPolynomial ι ℚ} {k k' : ℤ}
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) (h : a * b = w) (j : ℤ) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((((koszul n a b k ha hb).ofEq h).gradingShift j).tensor (koszul n a' b' k' ha' hb')).d
      = Matrix.kroneckerMap (· * ·) !![0, b; a, 0] (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
        + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1] !![0, b'; a', 0] := by
  refine (@GradedFactorization.toMatrix_tensor_d ι n _ _
    (((koszul n a b k ha hb).ofEq h).gradingShift j) (koszul n a' b' k' ha' hb')
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))).trans ?_
  congr 1
  · congr 1
    exact LinearMap.toMatrix'_toLin' _
  · congr 1
    · show Matrix.diagonal (fun g : Fin 2 =>
        ((paritySign (if g = 0 then 0 else 1) : ℤ) : MvPolynomial ι ℚ)) = !![1, 0; 0, -1]
      refine Matrix.ext fun i i' => ?_
      fin_cases i <;> fin_cases i' <;> simp [paritySign, show (1 : ZMod 2) ≠ 0 by decide]
    · exact LinearMap.toMatrix'_toLin' _

/-- The homomorphism `{a, b} → {a', b'}` between two Koszul factorizations of rank one of the
same potential, with the gradings shifted by `j` and by `j'`, that multiplies the basis element
of parity `0` by `u` and the basis element of parity `1` by `v`, where `a v = u a'` and
`b u = v b'`. -/
noncomputable def koszulHom (n : ℕ) {a b a' b' w : MvPolynomial ι ℚ} {k k' : ℤ}
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) (h : a * b = w) (h' : a' * b' = w) (j j' : ℤ)
    (u v : MvPolynomial ι ℚ) (hu : HasDegree u (j - j')) (hv : HasDegree v (j - j' + (k' - k)))
    (h₁ : a * v = u * a') (h₂ : b * u = v * b') :
    ((koszul n a b k ha hb).ofEq h).gradingShift j ⟶
      ((koszul n a' b' k' ha' hb').ofEq h').gradingShift j' :=
  ⟨Matrix.toLin' !![u, 0; 0, v], by
    show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) (fun g => if g = 0 then 0 else 1)
      (fun g => (if g = 0 then 0 else n + 1 - k) + j) (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g => if g = 0 then 0 else 1) (fun g => (if g = 0 then 0 else n + 1 - k') + j')
      (Matrix.toLin' !![u, 0; 0, v]) 0 0
    refine (isGradedMap_matrix_iff _ _ _ _ _ _ _).2 fun g g' => ?_
    fin_cases g <;> fin_cases g'
    · exact ⟨fun hne => absurd (add_zero _).symm hne, by simpa using hu⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (add_zero _).symm hne, hv.congr ?_⟩
      simp
      ring, by
    show Matrix.toLin' !![u, 0; 0, v] ∘ₗ Matrix.toLin' !![0, b; a, 0]
      = Matrix.toLin' !![0, b'; a', 0] ∘ₗ Matrix.toLin' !![u, 0; 0, v]
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    congr 1
    ext i i'
    fin_cases i <;> fin_cases i' <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_comm, h₂, mul_comm]
    · rw [mul_comm, h₁, mul_comm]⟩

end MatrixFactorization
