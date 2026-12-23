/-
The Seifert form of a knot with Alexander polynomial one in an adapted symplectic basis.
-/
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Knot.AlgebraicallySlice.Metabolic
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Seifert form of a knot with Alexander polynomial one

A Seifert matrix `V` with `det (t V - Vᵀ) = t ^ g` vanishes, in some symplectic basis
`a₁, …, a_g, b₁, …, b_g`, on the curves `aᵢ`: it is `!![0, U; L, C]` with `U - Lᵀ = 1` and `C`
symmetric. The same determinant makes `t U - Lᵀ` invertible over the Laurent polynomials: this is
the matrix of the equivariant intersection numbers of the discs on the `aᵢ` with the spheres over
the `bᵢ` in the complement of the pushed in Seifert surface.

## Main results

* `TopologicalFour.InfiniteCyclic.exists_symplectic_metaboliser`: the adapted symplectic basis.
* `TopologicalFour.InfiniteCyclic.isUnit_det_pencil_block`: the invertibility of `t U - Lᵀ`.
* `TopologicalFour.InfiniteCyclic.exists_seifertMatrix_alexander_one`: both for a knot of the 3-sphere with
  Alexander polynomial one.
-/

open scoped Manifold Matrix LaurentPolynomial
open Matrix Polynomial

namespace TopologicalFour.InfiniteCyclic

variable {g : ℕ}

/-- The strictly upper part of an integer matrix that is skew with zero diagonal differs from its
transpose by the matrix. -/
theorem exists_sub_transpose_eq_of_skew {n : Type*} [LinearOrder n] (K : Matrix n n ℤ)
    (hK : Kᵀ = -K) : ∃ M : Matrix n n ℤ, M - Mᵀ = K := by
  refine ⟨Matrix.of fun i j => if i < j then K i j else 0, ?_⟩
  ext i j
  have h : K j i = -K i j := by simpa using congrFun (congrFun hK i) j
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.transpose_apply]
  rcases lt_trichotomy i j with h' | h' | h'
  · simp [h', h'.not_gt]
  · subst h'
    simp only [lt_self_iff_false, if_false, sub_zero]
    omega
  · simp only [h'.not_gt, if_false, h', if_true, h, zero_sub, neg_neg]

/-- If the upper left block vanishes, the determinant of the whole is a unit exactly when those of
the two blocks beside it are. -/
theorem isUnit_det_of_zero_block {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B D : Matrix n n R} (h : IsUnit (Matrix.fromBlocks 0 A B D).det) :
    IsUnit A.det ∧ IsUnit B.det := by
  have e : Matrix.fromBlocks 0 A B D =
      Matrix.fromBlocks A 0 D B * Matrix.fromBlocks 0 1 1 0 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [e, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂] at h
  have h' := isUnit_of_mul_isUnit_left h
  exact ⟨isUnit_of_mul_isUnit_left h', isUnit_of_mul_isUnit_right h'⟩

/-- The pencil of a block matrix with vanishing upper left corner. -/
theorem pencil_fromBlocks {R n : Type*} [CommRing R] (t : R) (f : ℤ →+* R) (U L C : Matrix n n ℤ) :
    t • (Matrix.fromBlocks 0 U L C).map f - (Matrix.fromBlocks 0 U L C)ᵀ.map f =
      Matrix.fromBlocks 0 (t • U.map f - Lᵀ.map f) (t • L.map f - Uᵀ.map f)
        (t • C.map f - Cᵀ.map f) := by
  ext (i | i) (j | j) <;> simp

/-- **The adapted symplectic basis.** If `det (t V - Vᵀ) = t ^ g` for an integer matrix of size
`2g`, a unimodular change of basis `P` brings `V` to `!![0, U; L, C]` with `U - Lᵀ = 1` and `C`
symmetric, so that `V - Vᵀ` becomes the standard symplectic form. -/
theorem exists_symplectic_metaboliser (V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hV : ((Polynomial.X : ℤ[X]) • V.map Polynomial.C - Vᵀ.map Polynomial.C).det =
      Polynomial.X ^ g) :
    ∃ (P : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ) (Q : Matrix (Fin g ⊕ Fin g) (Fin (2 * g)) ℤ)
      (U L C : Matrix (Fin g) (Fin g) ℤ), P * Q = 1 ∧ Q * P = 1 ∧
      Pᵀ * V * P = Matrix.fromBlocks 0 U L C ∧ U - Lᵀ = 1 ∧ Cᵀ = C := by
  obtain ⟨P₀, hP₀, hzero⟩ := Matrix.exists_even_block_eq_zero g V hV
  have hJ : IsUnit (V - Vᵀ).det := by
    have h := congrArg (evalRingHom (1 : ℤ)) hV
    rw [RingHom.map_det] at h
    have e : (evalRingHom (1 : ℤ)).mapMatrix
        ((Polynomial.X : ℤ[X]) • V.map Polynomial.C - Vᵀ.map Polynomial.C) = V - Vᵀ := by
      ext i j
      simp
    rw [e] at h
    rw [h]
    simp
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) :=
    (Equiv.ofBijective
      (Sum.elim (fun i : Fin g => (⟨2 * i.val, by omega⟩ : Fin (2 * g)))
        (fun i : Fin g => (⟨2 * i.val + 1, by omega⟩ : Fin (2 * g))))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
        rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at h
        · exact congrArg _ (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg _ (Fin.ext (by omega)), by simp [two_mul]⟩))
  have he : ∀ i : Fin g, Even (e (Sum.inl i)).val := fun i => even_two_mul _
  -- the basis with vanishing first block
  set W := (P₀ᵀ * V * P₀).submatrix e e with hWdef
  have hW : W = Matrix.fromBlocks 0 W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks W]
    congr 1
    ext i j
    exact hzero _ _ (he i) (he j)
  set U₀ := W.toBlocks₁₂
  set L₀ := W.toBlocks₂₁
  set C₀ := W.toBlocks₂₂
  have hWJ : IsUnit (W - Wᵀ).det := by
    have : W - Wᵀ = (P₀ᵀ * (V - Vᵀ) * P₀).submatrix e e := by
      ext i j
      simp [hWdef, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    exact (hP₀.mul hJ).mul hP₀
  have hblocks : W - Wᵀ =
      Matrix.fromBlocks 0 (U₀ - L₀ᵀ) (L₀ - U₀ᵀ) (C₀ - C₀ᵀ) := by
    conv_lhs => rw [hW]
    ext (i | i) (j | j) <;> simp
  rw [hblocks] at hWJ
  have hB : IsUnit (U₀ - L₀ᵀ).det := (isUnit_det_of_zero_block hWJ).1
  -- the dual basis of the second block, made symplectic
  set B := (U₀ - L₀ᵀ)⁻¹ with hBdef
  obtain ⟨M, hM⟩ := exists_sub_transpose_eq_of_skew (Bᵀ * (C₀ - C₀ᵀ) * B) (by
    simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc])
  have hBu : IsUnit B.det := Matrix.isUnit_nonsing_inv_det _ hB
  let R : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 1 M 0 B
  have hR : IsUnit R.det := by
    simpa [R, Matrix.det_fromBlocks_zero₂₁] using hBu
  refine ⟨P₀.submatrix id e * R, R⁻¹ * P₀⁻¹.submatrix e id, U₀ * B, Bᵀ * L₀,
    Mᵀ * U₀ * B + Bᵀ * L₀ * M + Bᵀ * C₀ * B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hR, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hP₀]
    rfl
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ R, ← Matrix.submatrix_mul (M := P₀⁻¹)
      (e₁ := e) (e₂ := id) (e₃ := e) _ Function.bijective_id, Matrix.nonsing_inv_mul _ hP₀,
      Matrix.submatrix_one_equiv, Matrix.one_mul, Matrix.nonsing_inv_mul _ hR]
  · have h1 : (P₀.submatrix id e)ᵀ * V * P₀.submatrix id e = W := by
      ext i j
      simp [hWdef, Matrix.mul_apply, Matrix.submatrix_apply]
    calc (P₀.submatrix id e * R)ᵀ * V * (P₀.submatrix id e * R)
        = Rᵀ * ((P₀.submatrix id e)ᵀ * V * P₀.submatrix id e) * R := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * Matrix.fromBlocks 0 U₀ L₀ C₀ * R := by rw [h1, ← hW]
      _ = _ := by
        simp only [R, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.transpose_one, Matrix.transpose_zero]
        congr 1 <;> simp [Matrix.mul_assoc, Matrix.add_mul]; abel
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.sub_mul, hBdef,
      Matrix.mul_nonsing_inv _ hB]
  · have hK : Mᵀ * (U₀ - L₀ᵀ) * B - Bᵀ * (U₀ - L₀ᵀ)ᵀ * M + Bᵀ * (C₀ - C₀ᵀ) * B = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ hB, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, ← hM]
      abel
    rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, ← hK]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_assoc]
    abel

/-- **The discs meet the spheres by an invertible matrix.** If the pencil of `!![0, U; L, C]` has
a unit as its determinant, then `t U - Lᵀ` is invertible. -/
theorem isUnit_det_pencil_block {U L C : Matrix (Fin g) (Fin g) ℤ}
    {P : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ} {Q : Matrix (Fin g ⊕ Fin g) (Fin (2 * g)) ℤ}
    (hPQ : P * Q = 1) {V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ}
    (hP : Pᵀ * V * P = Matrix.fromBlocks 0 U L C)
    (hV : ((Polynomial.X : ℤ[X]) • V.map Polynomial.C - Vᵀ.map Polynomial.C).det =
      Polynomial.X ^ g) :
    IsUnit ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • U.map LaurentPolynomial.C -
      Lᵀ.map LaurentPolynomial.C).det := by
  let ι : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  have hu : IsUnit (P.submatrix id ι).det :=
    Matrix.isUnit_det_of_right_inverse (B := Q.submatrix ι id)
      (by rw [Matrix.submatrix_mul_equiv, hPQ]; rfl)
  have hconj : (P.submatrix id ι)ᵀ * V * P.submatrix id ι =
      (Matrix.fromBlocks 0 U L C).submatrix ι ι := by
    rw [← hP]
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  have hdet := Matrix.det_pencil_congr V (P.submatrix id ι) hu
  rw [hconj, hV] at hdet
  have hpencil := congrArg (Polynomial.toLaurent : ℤ[X] →+* ℤ[T;T⁻¹]) hdet
  rw [map_pow, Polynomial.toLaurent_X, RingHom.map_det] at hpencil
  have e : (Polynomial.toLaurent : ℤ[X] →+* ℤ[T;T⁻¹]).mapMatrix
      ((Polynomial.X : ℤ[X]) • ((Matrix.fromBlocks 0 U L C).submatrix ι ι).map Polynomial.C -
        ((Matrix.fromBlocks 0 U L C).submatrix ι ι)ᵀ.map Polynomial.C) =
      ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • (Matrix.fromBlocks 0 U L C).map LaurentPolynomial.C -
        (Matrix.fromBlocks 0 U L C)ᵀ.map LaurentPolynomial.C).submatrix ι ι := by
    ext i j : 2
    simp
  rw [e, Matrix.det_submatrix_equiv_self, pencil_fromBlocks] at hpencil
  have h := (LaurentPolynomial.isUnit_T (R := ℤ) 1).pow g
  rw [← hpencil] at h
  exact (isUnit_det_of_zero_block h).1

/-- A knot of the 3-sphere with Alexander polynomial one is isotopic to the image of a knot of
`ℝ³` with a Seifert matrix of size `2g` whose pencil has determinant `t ^ g`. -/
theorem exists_seifertMatrix_alexander_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Alexander.IsAlexanderPolynomial ↥K.carrierᶜ (1 : ℤ[T;T⁻¹])) :
    ∃ (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (g : ℕ)
      (V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      k.toSphere.IsotopicB K ∧ Knot.IsSeifertMatrix k V ∧
        ((Polynomial.X : ℤ[X]) • V.map Polynomial.C - Vᵀ.map Polynomial.C).det =
          Polynomial.X ^ g := by
  obtain ⟨k, hk'⟩ := Knot.Link.exists_isotopic_toSphere K
  have hk := hk'.symm
  obtain ⟨r, S, hS⟩ := Knot.exists_isSeifertMatrix k
  have hdet := (Alexander.conwayNormalized_eq_det_of_isSeifertMatrix K k hk S hS).2 1 hK
    Alexander.isConwayNormalized_one
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, mul_zero] at hdet
  refine ⟨k, r, S, hk, hS, ?_⟩
  apply Polynomial.expand_injective (R := ℤ) two_pos
  apply Polynomial.toLaurent_injective
  rw [map_pow, Polynomial.expand_X, ← pow_mul, map_pow, Polynomial.toLaurent_X, AlgHom.map_det,
    RingHom.map_det]
  have hsmul : ∀ M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℤ[T;T⁻¹],
      ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • M).det =
        (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ (2 * r) * M.det := fun M => by
    rw [Matrix.det_smul, Fintype.card_fin]
  conv_rhs => rw [← mul_one ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ (2 * r))]
  conv_rhs => enter [2]; rw [show (1 : ℤ[T;T⁻¹]) = _ from hdet]
  rw [← hsmul]
  congr 1
  ext i j : 2
  simp [Matrix.map_apply, Polynomial.toLaurent_X, sq, mul_sub, ← mul_assoc,
    ← LaurentPolynomial.T_add]

end TopologicalFour.InfiniteCyclic
