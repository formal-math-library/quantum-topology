import Canon.Lemmas.MatrixFactorization.KoszulRow
import Canon.Lemmas.MatrixFactorization.KoszulRowComplex
import Canon.Lemmas.MatrixFactorization.ExclusionComplex
import Canon.Lemmas.MatrixFactorization.RankOneRestrict
import Mathlib.Tactic.LinearCombination

/-!
# Row operations on the complex of two Koszul factorizations of rank one

The tensor product of the complex `{α β, γ} ⇄ {α, β γ}` of two Koszul factorizations of rank one
(`MatrixFactorization.koszulRowComplex`) with a Koszul factorization `{a, e}` depends, up to
equivalence, only on `γ`, on `e`, on the class of `β` modulo `e` and on the potential, as soon
as `(β + e) γ` and `e` have no common factor: the entry `β` may be replaced by `β + e`, and the
entries `α` and `a` are then determined by the potential up to a row operation.

The two vertices change by row operations on a tensor product of two Koszul factorizations of
rank one, which are isomorphisms given by matrices in the basis `eᵢ ⊗ eⱼ`.  For the change of
`β` the two isomorphisms intertwine the differentials of the two complexes only up to a
homotopy (multiplication by `e` is homotopic to zero on a tensor product with `{a, e}`); an
isomorphism of the complexes themselves does not exist in general, because the cokernels of the
two differentials are annihilated by `β` and by `β + e`.

## Main definitions and results

* `MatrixFactorization.koszulPairIso`: the row operations
  `{a₁, b₁} ⊗ {a₂, b₂} ≅ {a₁ + l b₂, b₁ - m b₂} ⊗ {a₂ + m a₁ - l (b₁ - m b₂), b₂}`.
* `MatrixFactorization.GradedFactorization.homotopic_of_toMatrix`: homotopies from matrices.
* `MatrixFactorization.ComplexEquiv.double_of_homotopic`: complexes of two terms with isomorphic
  terms and differentials that correspond up to homotopy are equivalent.
* `MatrixFactorization.complexEquiv_koszulRowComplex_tensor`: the change of `β`, `α` and `a`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

section Matrices

variable {A : Type*} [CommRing A]

/-- The matrix of the differential of the tensor product `{a₁, b₁} ⊗ {a₂, b₂}` of two Koszul
factorizations of rank one, in the basis `eᵢ ⊗ eⱼ`. -/
def koszulPairMatrix (a₁ b₁ a₂ b₂ : A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  Matrix.kroneckerMap (· * ·) !![0, b₁; a₁, 0] (1 : Matrix (Fin 2) (Fin 2) A)
    + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1] !![0, b₂; a₂, 0]

/-- The matrix of a row operation, in the basis `eᵢ ⊗ eⱼ`: it takes `e₀ ⊗ e₀` to
`e₀ ⊗ e₀ + l e₁ ⊗ e₁` and `e₁ ⊗ e₀` to `e₁ ⊗ e₀ + m e₀ ⊗ e₁`, and fixes `e₀ ⊗ e₁` and
`e₁ ⊗ e₁`. -/
def koszulRowMatrix (l m : A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  1 + Matrix.single (1, 1) (0, 0) l + Matrix.single (0, 1) (1, 0) m

/-- The matrix of the tensor product of the diagonal map `(u, v)` with the identity, in the
basis `eᵢ ⊗ eⱼ`. -/
def koszulChiMatrix (u v : A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  Matrix.kroneckerMap (· * ·) !![u, 0; 0, v] (1 : Matrix (Fin 2) (Fin 2) A)

/-- The matrices of the row operations with opposite parameters are inverse to each other. -/
theorem koszulRowMatrix_mul_neg (l m : A) :
    koszulRowMatrix l m * koszulRowMatrix (-l) (-m) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j'
  all_goals simp [koszulRowMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.single_apply]

/-- The matrix of a row operation intertwines the differential of `{a₁, b₁} ⊗ {a₂, b₂}` with
that of `{a₁ + l b₂, b₁ - m b₂} ⊗ {a₂ + m a₁ - l (b₁ - m b₂), b₂}`. -/
theorem koszulRowMatrix_mul_koszulPairMatrix (a₁ b₁ a₂ b₂ l m : A) :
    koszulRowMatrix l m * koszulPairMatrix a₁ b₁ a₂ b₂
      = koszulPairMatrix (a₁ + l * b₂) (b₁ - m * b₂) (a₂ + m * a₁ - l * (b₁ - m * b₂)) b₂
        * koszulRowMatrix l m := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j'
  all_goals simp [koszulRowMatrix, koszulPairMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.single_apply]
  all_goals ring

/-- The row operations on the two vertices of `{α β, γ} ⊗ {a, e} → {α, β γ} ⊗ {a, e}` that
replace `β` by `β + e` and `α` by `α + t e` intertwine the maps `(β, 1) ⊗ 1` and
`(β + e, 1) ⊗ 1` up to the homotopy `e₀ ⊗ e₀ ↦ e₀ ⊗ e₁`. -/
theorem koszulChiMatrix_mul_sub_zero (α β γ a e t b₁' a₂' : A) :
    koszulChiMatrix (β + e) 1 * koszulRowMatrix (α + t * (β + e)) 0
        - koszulRowMatrix t (-γ) * koszulChiMatrix β 1
      = Matrix.single (0, 1) (0, 0) 1 * koszulPairMatrix (α * β) γ a e
        + koszulPairMatrix (α + t * e) b₁' a₂' e * Matrix.single (0, 1) (0, 0) 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j'
  all_goals simp [koszulRowMatrix, koszulPairMatrix, koszulChiMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.single_apply]
  all_goals ring

/-- The row operations on the two vertices of `{α, β γ} ⊗ {a, e} → {α β, γ} ⊗ {a, e}` that
replace `β` by `β + e` and `α` by `α + t e` intertwine the maps `(1, β) ⊗ 1` and
`(1, β + e) ⊗ 1` up to the homotopy `e₁ ⊗ e₀ ↦ -e₁ ⊗ e₁`. -/
theorem koszulChiMatrix_mul_sub_one (α β γ a e t a₁' a₂' : A) :
    koszulChiMatrix 1 (β + e) * koszulRowMatrix t (-γ)
        - koszulRowMatrix (α + t * (β + e)) 0 * koszulChiMatrix 1 β
      = Matrix.single (1, 1) (1, 0) (-1) * koszulPairMatrix α (β * γ) a e
        + koszulPairMatrix a₁' γ a₂' e * Matrix.single (1, 1) (1, 0) (-1) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j'
  all_goals simp [koszulRowMatrix, koszulPairMatrix, koszulChiMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.single_apply]
  all_goals ring

end Matrices

section Entries

variable {G H : Type} [DecidableEq G] [DecidableEq H]

/-- The identity matrix has its nonzero entries in the blocks of equal parity, and they are
homogeneous of the degrees prescribed by one family of degrees. -/
theorem one_apply_graded (p : G → ZMod 2) (d : G → ℤ) (g h : G) :
    (p h ≠ p g → (1 : Matrix G G (MvPolynomial ι ℚ)) h g = 0) ∧
      HasDegree ((1 : Matrix G G (MvPolynomial ι ℚ)) h g) (d g - d h) := by
  by_cases hgh : h = g
  · subst hgh
    exact ⟨fun hne => absurd rfl hne, by simpa using HasDegree.one⟩
  · rw [Matrix.one_apply_ne hgh]
    exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- A matrix with one nonzero entry, homogeneous of the prescribed degree and in a block allowed
by the parities, has all its entries in the allowed blocks and of the prescribed degrees. -/
theorem single_apply_graded (pG : G → ZMod 2) (dG : G → ℤ) (pH : H → ZMod 2) (dH : H → ℤ)
    (h₀ : H) (g₀ : G) {x : MvPolynomial ι ℚ} (ε : ZMod 2) (k : ℤ) (hp : pH h₀ = pG g₀ + ε)
    (hx : HasDegree x (dG g₀ + k - dH h₀)) (g : G) (h : H) :
    (pH h ≠ pG g + ε → Matrix.single h₀ g₀ x h g = 0) ∧
      HasDegree (Matrix.single h₀ g₀ x h g) (dG g + k - dH h) := by
  rw [Matrix.single_apply]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    exact ⟨fun hne => absurd hp hne, hx⟩
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩

end Entries

/-- The parity of the basis element `eᵢ ⊗ eⱼ` of a tensor product of two Koszul factorizations
of rank one. -/
def koszulPairParity (x : Fin 2 × Fin 2) : ZMod 2 :=
  (if x.1 = 0 then 0 else 1) + (if x.2 = 0 then 0 else 1)

/-- The degree of the basis element `eᵢ ⊗ eⱼ` of the tensor product `{a₁, b₁}{j} ⊗ {a₂, b₂}`
of two Koszul factorizations of rank one with `a₁`, `a₂` of degrees `k₁`, `k₂`. -/
def koszulPairDeg (n : ℕ) (k₁ k₂ j : ℤ) (x : Fin 2 × Fin 2) : ℤ :=
  (if x.1 = 0 then 0 else n + 1 - k₁) + j + (if x.2 = 0 then 0 else n + 1 - k₂)

/-- The matrix of a row operation has its entries in the blocks of equal parity, homogeneous of
the degrees prescribed by the degrees of the basis elements `eᵢ ⊗ eⱼ`. -/
theorem koszulRowMatrix_apply_graded (n : ℕ) (k₁ k₂ j : ℤ) {l m : MvPolynomial ι ℚ}
    (hl : HasDegree l (k₁ + k₂ - 2 * (n + 1))) (hm : HasDegree m (k₂ - k₁))
    (g h : Fin 2 × Fin 2) :
    (koszulPairParity h ≠ koszulPairParity g → koszulRowMatrix l m h g = 0) ∧
      HasDegree (koszulRowMatrix l m h g)
        (koszulPairDeg n k₁ k₂ j g - koszulPairDeg n k₁ k₂ j h) := by
  have c₁ := one_apply_graded (ι := ι) koszulPairParity (koszulPairDeg n k₁ k₂ j) g h
  have c₂ := single_apply_graded koszulPairParity (koszulPairDeg n k₁ k₂ j) koszulPairParity
    (koszulPairDeg n k₁ k₂ j) (1, 1) (0, 0) (x := l) 0 0 (by decide)
    (hl.congr (by simp [koszulPairDeg]; ring)) g h
  have c₃ := single_apply_graded koszulPairParity (koszulPairDeg n k₁ k₂ j) koszulPairParity
    (koszulPairDeg n k₁ k₂ j) (0, 1) (1, 0) (x := m) 0 0 (by decide)
    (hm.congr (by simp [koszulPairDeg]; ring)) g h
  simp only [add_zero] at c₂ c₃
  refine ⟨fun hne => ?_, ?_⟩
  · show (1 : Matrix _ _ (MvPolynomial ι ℚ)) h g + Matrix.single (1, 1) (0, 0) l h g
      + Matrix.single (0, 1) (1, 0) m h g = 0
    rw [c₁.1 hne, c₂.1 hne, c₃.1 hne, add_zero, add_zero]
  · exact (c₁.2.add c₂.2).add c₃.2

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Two homomorphisms of graded factorizations with finite bases are homotopic as soon as the
difference of their matrices is `H D + D' H`, where `D` and `D'` are the matrices of the two
differentials and `H` is a matrix whose entries lie in the blocks of opposite parity and are
homogeneous of the degrees of a map of degree `-(n + 1)`. -/
theorem homotopic_of_toMatrix {M N : GradedFactorization ι n w} [Fintype M.Gen]
    [DecidableEq M.Gen] [Fintype N.Gen] [DecidableEq N.Gen] (f g : M ⟶ N)
    (H : Matrix N.Gen M.Gen (MvPolynomial ι ℚ))
    (hH : ∀ x y, (N.parity y ≠ M.parity x + 1 → H y x = 0) ∧
      HasDegree (H y x) (M.deg x + -(n + 1) - N.deg y))
    (e : LinearMap.toMatrix M.basis N.basis f.1 - LinearMap.toMatrix M.basis N.basis g.1
      = H * LinearMap.toMatrix M.basis M.basis M.d
        + LinearMap.toMatrix N.basis N.basis N.d * H) : Homotopic f g :=
  ⟨Matrix.toLin M.basis N.basis H, isGradedMap_toLin _ _ _ _ _ _ H 1 (-(n + 1)) hH, by
    apply (LinearMap.toMatrix M.basis N.basis).injective
    rw [map_sub, map_add, LinearMap.toMatrix_comp M.basis M.basis N.basis,
      LinearMap.toMatrix_comp M.basis N.basis N.basis, LinearMap.toMatrix_toLin, e]⟩

end GradedFactorization

section Pair

open GradedFactorization

variable {n : ℕ} {a₁ b₁ a₂ b₂ a₁' b₁' a₂' w₁ w₁' w : MvPolynomial ι ℚ} {k₁ k₂ : ℤ}

/-- The matrix of the differential of `{a₁, b₁}{j} ⊗ {a₂, b₂}`, read as a factorization of a
potential `w`, in the basis `eᵢ ⊗ eⱼ`. -/
theorem toMatrix_koszul_tensor_koszul_ofEq_d (ha₁ : HasDegree a₁ k₁)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) (h₁ : a₁ * b₁ = w₁) (h : w₁ + a₂ * b₂ = w) (j : ℤ) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (((((koszul n a₁ b₁ k₁ ha₁ hb₁).ofEq h₁).gradingShift j).tensor
          (koszul n a₂ b₂ k₂ ha₂ hb₂)).ofEq h).d
      = koszulPairMatrix a₁ b₁ a₂ b₂ :=
  toMatrix_koszul_tensor_koszul_d n ha₁ hb₁ ha₂ hb₂ h₁ j

/-- **Row operations on a tensor product of two Koszul factorizations of rank one.**  The
factorization `{a₁, b₁}{j} ⊗ {a₂, b₂}` is isomorphic to
`{a₁ + l b₂, b₁ - m b₂}{j} ⊗ {a₂ + m a₁ - l (b₁ - m b₂), b₂}`: the isomorphism takes `e₀ ⊗ e₀`
to `e₀ ⊗ e₀ + l e₁ ⊗ e₁` and `e₁ ⊗ e₀` to `e₁ ⊗ e₀ + m e₀ ⊗ e₁`, and fixes `e₀ ⊗ e₁` and
`e₁ ⊗ e₁`.  For `m = 0` this is the operation that changes the two first entries, and for
`l = 0` the operation that changes the second entry of the first row and the first entry of the
second row. -/
noncomputable def koszulPairIso (n : ℕ) (ha₁ : HasDegree a₁ k₁)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) (ha₁' : HasDegree a₁' k₁)
    (hb₁' : HasDegree b₁' (2 * (n + 1) - k₁)) (ha₂' : HasDegree a₂' k₂) (h₁ : a₁ * b₁ = w₁)
    (h₁' : a₁' * b₁' = w₁') (h : w₁ + a₂ * b₂ = w₁' + a₂' * b₂) (j : ℤ)
    (l m : MvPolynomial ι ℚ) (hl : HasDegree l (k₁ + k₂ - 2 * (n + 1)))
    (hm : HasDegree m (k₂ - k₁)) (e₁ : a₁' = a₁ + l * b₂) (e₂ : b₁' = b₁ - m * b₂)
    (e₃ : a₂' = a₂ + m * a₁ - l * b₁') :
    ((((koszul n a₁ b₁ k₁ ha₁ hb₁).ofEq h₁).gradingShift j).tensor
        (koszul n a₂ b₂ k₂ ha₂ hb₂)).ofEq h ≅
      (((koszul n a₁' b₁' k₁ ha₁' hb₁').ofEq h₁').gradingShift j).tensor
        (koszul n a₂' b₂ k₂ ha₂' hb₂) :=
  @isoOfBasisMatrix ι n _ _ _ (inferInstanceAs (Fintype (Fin 2 × Fin 2)))
    (inferInstanceAs (DecidableEq (Fin 2 × Fin 2))) (inferInstanceAs (Fintype (Fin 2 × Fin 2)))
    (inferInstanceAs (DecidableEq (Fin 2 × Fin 2))) (koszulRowMatrix l m)
    (koszulRowMatrix (-l) (-m)) (koszulRowMatrix_mul_neg l m)
    (by
      have e := koszulRowMatrix_mul_neg (-l) (-m)
      rw [neg_neg, neg_neg] at e
      exact e)
    (fun g h => koszulRowMatrix_apply_graded n k₁ k₂ j hl hm g h)
    (fun h g => koszulRowMatrix_apply_graded n k₁ k₂ j hl.neg hm.neg h g)
    (by
      subst e₃ e₂ e₁
      exact (congrArg (koszulRowMatrix l m * ·)
        (toMatrix_koszul_tensor_koszul_ofEq_d ha₁ hb₁ ha₂ hb₂ h₁ h j)).trans
        ((koszulRowMatrix_mul_koszulPairMatrix a₁ b₁ a₂ b₂ l m).trans
          (congrArg (· * koszulRowMatrix l m)
            (toMatrix_koszul_tensor_koszul_d n ha₁' hb₁' ha₂' hb₂ h₁' j)).symm))

end Pair

section Chi

open GradedFactorization

variable {n : ℕ} {a b a' b' w a₂ b₂ : MvPolynomial ι ℚ} {k k' k₂ : ℤ}

/-- The matrix of the tensor product of a diagonal map `(u, v)` of Koszul factorizations of rank
one with the identity of a Koszul factorization of rank one, in the bases `eᵢ ⊗ eⱼ`. -/
theorem toMatrix_tensorMap_koszulHom (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k))
    (ha' : HasDegree a' k') (hb' : HasDegree b' (2 * (n + 1) - k')) (h : a * b = w)
    (h' : a' * b' = w) (j j' : ℤ) (u v : MvPolynomial ι ℚ) (hu : HasDegree u (j - j'))
    (hv : HasDegree v (j - j' + (k' - k))) (c₁ : a * v = u * a') (c₂ : b * u = v * b')
    (ha₂ : HasDegree a₂ k₂) (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (tensorMap (koszulHom n ha hb ha' hb' h h' j j' u v hu hv c₁ c₂)
          (𝟙 (koszul n a₂ b₂ k₂ ha₂ hb₂))).1
      = koszulChiMatrix u v := by
  show LinearMap.toMatrix _ _ (TensorProduct.map (Matrix.toLin' !![u, 0; 0, v]) LinearMap.id) = _
  rw [TensorProduct.toMatrix_map, LinearMap.toMatrix_id]
  congr 1
  exact LinearMap.toMatrix'_toLin' _

end Chi

section Double

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Two complexes of two graded factorizations are equivalent as soon as their terms are
isomorphic, by isomorphisms that intertwine the two differentials up to homotopy. -/
theorem ComplexEquiv.double_of_homotopic {X₀ X₁ Y₀ Y₁ : GradedFactorization ι n w}
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) (e₀ : X₀ ≅ Y₀) (e₁ : X₁ ≅ Y₁)
    (h : GradedFactorization.Homotopic (e₀.hom ≫ g) (f ≫ e₁.hom)) {i₀ i₁ : ℤ}
    (hi : (ComplexShape.up ℤ).Rel i₀ i₁) :
    ComplexEquiv (HomologicalComplex.double f hi) (HomologicalComplex.double g hi) := by
  have hne : i₀ ≠ i₁ := by
    rintro rfl
    simp at hi
  exact ComplexEquiv.of_hmfIso
    ((HomologicalComplex.doubleIsoMap (toHmfAll ι n w) f hi hne ((toHmfAll ι n w).map f)
        (Iso.refl _) (Iso.refl _) (by simp)).symm ≪≫
      HomologicalComplex.doubleIsoMap (toHmfAll ι n w) g hi hne ((toHmfAll ι n w).map f)
        ((toHmfAll ι n w).mapIso e₀) ((toHmfAll ι n w).mapIso e₁) (by
          show (toHmfAll ι n w).map e₀.hom ≫ (toHmfAll ι n w).map g
            = (toHmfAll ι n w).map f ≫ (toHmfAll ι n w).map e₁.hom
          rw [← Functor.map_comp, ← Functor.map_comp, toHmfAll_map_eq_iff]
          exact h))

end Double

section Homotopy

open GradedFactorization

variable {n : ℕ} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ w₁ w₁' w : MvPolynomial ι ℚ} {k₁ k₂ k₁' k₂' : ℤ}

/-- Two homomorphisms between tensor products of two Koszul factorizations of rank one are
homotopic as soon as the difference of their matrices in the bases `eᵢ ⊗ eⱼ` is `H D + D' H`,
where `D` and `D'` are the matrices of the two differentials and the entries of `H` lie in the
blocks of opposite parity and are homogeneous of the degrees of a map of degree `-(n + 1)`. -/
theorem homotopic_of_toMatrix_koszulPair (ha₁ : HasDegree a₁ k₁)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) (hc₁ : HasDegree c₁ k₁')
    (hd₁ : HasDegree d₁ (2 * (n + 1) - k₁')) (hc₂ : HasDegree c₂ k₂')
    (hd₂ : HasDegree d₂ (2 * (n + 1) - k₂')) (h₁ : a₁ * b₁ = w₁) (g₁ : c₁ * d₁ = w₁')
    (h : w₁ + a₂ * b₂ = w₁' + c₂ * d₂) (j j' : ℤ)
    (f f' : ((((koszul n a₁ b₁ k₁ ha₁ hb₁).ofEq h₁).gradingShift j).tensor
        (koszul n a₂ b₂ k₂ ha₂ hb₂)).ofEq h ⟶
      (((koszul n c₁ d₁ k₁' hc₁ hd₁).ofEq g₁).gradingShift j').tensor
        (koszul n c₂ d₂ k₂' hc₂ hd₂))
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial ι ℚ))
    (hH : ∀ x y, (koszulPairParity y ≠ koszulPairParity x + 1 → H y x = 0) ∧
      HasDegree (H y x) (koszulPairDeg n k₁ k₂ j x + -(n + 1) - koszulPairDeg n k₁' k₂' j' y))
    (e : LinearMap.toMatrix
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))) f.1
        - LinearMap.toMatrix
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
          ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
            (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))) f'.1
      = H * koszulPairMatrix a₁ b₁ a₂ b₂ + koszulPairMatrix c₁ d₁ c₂ d₂ * H) :
    Homotopic f f' :=
  @homotopic_of_toMatrix ι n _
    (((((koszul n a₁ b₁ k₁ ha₁ hb₁).ofEq h₁).gradingShift j).tensor
      (koszul n a₂ b₂ k₂ ha₂ hb₂)).ofEq h)
    ((((koszul n c₁ d₁ k₁' hc₁ hd₁).ofEq g₁).gradingShift j').tensor
      (koszul n c₂ d₂ k₂' hc₂ hd₂))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    f f' H hH
    (e.trans (congrArg₂ (fun D D' => H * D + D' * H)
      (toMatrix_koszul_tensor_koszul_ofEq_d ha₁ hb₁ ha₂ hb₂ h₁ h j).symm
      (toMatrix_koszul_tensor_koszul_d n hc₁ hd₁ hc₂ hd₂ g₁ j').symm))

end Homotopy

section Complex

open GradedFactorization

variable {n : ℕ} {α β γ a e α' a' t : MvPolynomial ι ℚ}

/-- The row operation on the vertex `{α, β γ} ⊗ {a, e}` that replaces `β` by `β + e` and `α`
by `α' = α + t e`: it takes `e₀ ⊗ e₀` to `e₀ ⊗ e₀ + t e₁ ⊗ e₁` and `e₁ ⊗ e₀` to
`e₁ ⊗ e₀ - γ e₀ ⊗ e₁`. -/
noncomputable def koszulRowOneTensorIso (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (ht : HasDegree t (2 * n - 2 + 2 * n - 2 * (n + 1))) (e₁ : α' = α + t * e)
    (e₂ : a' = a - α * γ - t * ((β + e) * γ)) (j : ℤ) :
    (ofEqFunctor hw).obj (((koszulRowOne n hα hβ hγ).gradingShift j).tensor
        (koszul n a e (2 * n) ha hb)) ≅
      ((koszulRowOne n hα' (hβ.add he) hγ).gradingShift j).tensor
        (koszul n a' e (2 * n) ha' hb') :=
  koszulPairIso n hα ((hβ.mul hγ).congr (by ring)) ha hb hα'
    (((hβ.add he).mul hγ).congr (by ring)) ha' rfl rfl hw j t (-γ) ht
    (hγ.neg.congr (by ring)) e₁ (by ring) (by rw [e₂]; ring)

/-- The row operation on the vertex `{α β, γ} ⊗ {a, e}` that replaces `β` by `β + e` and `α`
by `α' = α + t e`: it takes `e₀ ⊗ e₀` to `e₀ ⊗ e₀ + (α + t (β + e)) e₁ ⊗ e₁`. -/
noncomputable def koszulRowZeroTensorIso (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (ht : HasDegree t (2 * n - 2 + 2 * n - 2 * (n + 1))) (e₁ : α' = α + t * e)
    (e₂ : a' = a - α * γ - t * ((β + e) * γ)) (j : ℤ) :
    (ofEqFunctor hw).obj (((koszulRowZero n hα hβ hγ).gradingShift j).tensor
        (koszul n a e (2 * n) ha hb)) ≅
      ((koszulRowZero n hα' (hβ.add he) hγ).gradingShift j).tensor
        (koszul n a' e (2 * n) ha' hb') :=
  koszulPairIso n ((hα.mul hβ).congr (by ring)) (hγ.congr (by ring)) ha hb
    ((hα'.mul (hβ.add he)).congr (by ring)) (hγ.congr (by ring)) ha' (mul_assoc α β γ)
    (mul_assoc α' (β + e) γ) hw j (α + t * (β + e)) 0
    ((hα.add ((ht.mul (hβ.add he)).congr (by ring))).congr (by ring)) (HasDegree.zero _)
    (by rw [e₁]; ring) (by ring) (by rw [e₂]; ring)

/-- The matrix of the row operation on the vertex `{α, β γ} ⊗ {a, e}`. -/
theorem toMatrix_koszulRowOneTensorIso_hom (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (ht : HasDegree t (2 * n - 2 + 2 * n - 2 * (n + 1))) (e₁ : α' = α + t * e)
    (e₂ : a' = a - α * γ - t * ((β + e) * γ)) (j : ℤ) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (koszulRowOneTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ j).hom.1
      = koszulRowMatrix t (-γ) :=
  LinearMap.toMatrix_toLin _ _ _

/-- The matrix of the row operation on the vertex `{α β, γ} ⊗ {a, e}`. -/
theorem toMatrix_koszulRowZeroTensorIso_hom (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (ht : HasDegree t (2 * n - 2 + 2 * n - 2 * (n + 1))) (e₁ : α' = α + t * e)
    (e₂ : a' = a - α * γ - t * ((β + e) * γ)) (j : ℤ) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (koszulRowZeroTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ j).hom.1
      = koszulRowMatrix (α + t * (β + e)) 0 :=
  LinearMap.toMatrix_toLin _ _ _

/-- The matrix of the tensor product of the map `(1, β)` with the identity of `{a, e}`. -/
theorem toMatrix_tensorMap_koszulRowChiOne (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n)) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (tensorMap (koszulRowChiOne n hα hβ hγ) (𝟙 (koszul n a e (2 * n) ha hb))).1
      = koszulChiMatrix 1 β :=
  toMatrix_tensorMap_koszulHom _ _ _ _ _ _ (-1 + n) (n - 1) 1 β _ _ _ _ ha hb

/-- The matrix of the tensor product of the map `(β, 1)` with the identity of `{a, e}`. -/
theorem toMatrix_tensorMap_koszulRowChiZero (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n)) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (tensorMap (koszulRowChiZero n hα hβ hγ) (𝟙 (koszul n a e (2 * n) ha hb))).1
      = koszulChiMatrix β 1 :=
  toMatrix_tensorMap_koszulHom _ _ _ _ _ _ (1 - n) (-1 + -n) β 1 _ _ _ _ ha hb

/-- The row operations on the two vertices intertwine the differentials `(1, β) ⊗ 1` and
`(1, β + e) ⊗ 1` of the two complexes up to homotopy. -/
theorem homotopic_koszulRowChiOne_tensor (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (ht : HasDegree t (2 * n - 2 + 2 * n - 2 * (n + 1))) (e₁ : α' = α + t * e)
    (e₂ : a' = a - α * γ - t * ((β + e) * γ)) :
    Homotopic
      ((koszulRowOneTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (-1 + n)).hom ≫
        tensorMap (koszulRowChiOne n hα' (hβ.add he) hγ) (𝟙 (koszul n a' e (2 * n) ha' hb')))
      ((ofEqFunctor hw).map (tensorMap (koszulRowChiOne n hα hβ hγ)
          (𝟙 (koszul n a e (2 * n) ha hb))) ≫
        (koszulRowZeroTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (n - 1)).hom) := by
  refine homotopic_of_toMatrix_koszulPair hα ((hβ.mul hγ).congr (by ring)) ha hb
    ((hα'.mul (hβ.add he)).congr (by ring)) (hγ.congr (by ring)) ha' hb' rfl
    (mul_assoc α' (β + e) γ) hw (-1 + n) (n - 1) _ _
    (Matrix.single ((1 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) (-1))
    (fun x y => single_apply_graded koszulPairParity
      (koszulPairDeg n (2 * n - 2) (2 * n) (-1 + n)) koszulPairParity
      (koszulPairDeg n (2 * n) (2 * n) (n - 1)) (1, 1) (1, 0) 1 (-(n + 1)) (by decide)
      (HasDegree.one.neg.congr (by simp [koszulPairDeg]; ring)) x y) ?_
  exact (congrArg₂ (· - ·)
    ((LinearMap.toMatrix_comp _ _ _ _ _).trans (congrArg₂ (· * ·)
      (toMatrix_tensorMap_koszulRowChiOne hα' (hβ.add he) hγ ha' hb')
      (toMatrix_koszulRowOneTensorIso_hom hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (-1 + n))))
    ((LinearMap.toMatrix_comp _ _ _ _ _).trans (congrArg₂ (· * ·)
      (toMatrix_koszulRowZeroTensorIso_hom hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (n - 1))
      (toMatrix_tensorMap_koszulRowChiOne hα hβ hγ ha hb)))).trans
    (koszulChiMatrix_mul_sub_one α β γ a e t (α' * (β + e)) a')

/-- The row operations on the two vertices intertwine the differentials `(β, 1) ⊗ 1` and
`(β + e, 1) ⊗ 1` of the two complexes up to homotopy. -/
theorem homotopic_koszulRowChiZero_tensor (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (ht : HasDegree t (2 * n - 2 + 2 * n - 2 * (n + 1))) (e₁ : α' = α + t * e)
    (e₂ : a' = a - α * γ - t * ((β + e) * γ)) :
    Homotopic
      ((koszulRowZeroTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (1 - n)).hom ≫
        tensorMap (koszulRowChiZero n hα' (hβ.add he) hγ) (𝟙 (koszul n a' e (2 * n) ha' hb')))
      ((ofEqFunctor hw).map (tensorMap (koszulRowChiZero n hα hβ hγ)
          (𝟙 (koszul n a e (2 * n) ha hb))) ≫
        (koszulRowOneTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (-1 + -n)).hom) := by
  refine homotopic_of_toMatrix_koszulPair ((hα.mul hβ).congr (by ring)) (hγ.congr (by ring)) ha
    hb hα' (((hβ.add he).mul hγ).congr (by ring)) ha' hb' (mul_assoc α β γ) rfl hw (1 - n)
    (-1 + -n) _ _ (Matrix.single ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) 1)
    (fun x y => single_apply_graded koszulPairParity
      (koszulPairDeg n (2 * n) (2 * n) (1 - n)) koszulPairParity
      (koszulPairDeg n (2 * n - 2) (2 * n) (-1 + -n)) (0, 1) (0, 0) 1 (-(n + 1)) (by decide)
      (HasDegree.one.congr (by simp [koszulPairDeg]; ring)) x y) ?_
  have key := koszulChiMatrix_mul_sub_zero α β γ a e t ((β + e) * γ) a'
  rw [← e₁] at key
  exact (congrArg₂ (· - ·)
    ((LinearMap.toMatrix_comp _ _ _ _ _).trans (congrArg₂ (· * ·)
      (toMatrix_tensorMap_koszulRowChiZero hα' (hβ.add he) hγ ha' hb')
      (toMatrix_koszulRowZeroTensorIso_hom hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (1 - n))))
    ((LinearMap.toMatrix_comp _ _ _ _ _).trans (congrArg₂ (· * ·)
      (toMatrix_koszulRowOneTensorIso_hom hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (-1 + -n))
      (toMatrix_tensorMap_koszulRowChiZero hα hβ hγ ha hb)))).trans key

/-- **Row operations on the complex of two Koszul factorizations of rank one.**  Let `(β + e) γ`
and `e` have no common factor.  The tensor product of the complex `{α β, γ} ⇄ {α, β γ}` with a
Koszul factorization `{a, e}` is equivalent to the tensor product of the complex
`{α' (β + e), γ} ⇄ {α', (β + e) γ}` with `{a', e}`, for all `α'`, `a'` that give the same
potential.  (The two complexes are not isomorphic in general: the cokernels of their
differentials are annihilated by `β` and by `β + e`.) -/
theorem complexEquiv_koszulRowComplex_tensor (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
    (hγ : HasDegree γ 2) (he : HasDegree e 2) (hα' : HasDegree α' (2 * n - 2))
    (ha : HasDegree a (2 * n)) (hb : HasDegree e (2 * (n + 1) - 2 * n))
    (ha' : HasDegree a' (2 * n)) (hb' : HasDegree e (2 * (n + 1) - 2 * n))
    (hw : α * (β * γ) + a * e = α' * ((β + e) * γ) + a' * e)
    (hrel : IsRelPrime ((β + e) * γ) e) (positive : Bool) :
    ComplexEquiv
      (((ofEqFunctor hw).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (tensorComplex (koszulRowComplex n hα hβ hγ positive)
          (singleComplex (koszul n a e (2 * n) ha hb))))
      (tensorComplex (koszulRowComplex n hα' (hβ.add he) hγ positive)
        (singleComplex (koszul n a' e (2 * n) ha' hb'))) := by
  obtain ⟨c, hc, e₁, e₂⟩ := exists_eq_sub_mul_and_eq_add_mul_of_isRelPrime n hα
    (((hβ.add he).mul hγ).congr (by ring)) (ha.sub ((hα.mul hγ).congr (by ring))) hb hα' ha'
    hrel (show α * ((β + e) * γ) + (a - α * γ) * e = α' * ((β + e) * γ) + a' * e by
      linear_combination hw)
  have ht : HasDegree (-c) (2 * n - 2 + 2 * n - 2 * (n + 1)) := hc.neg
  replace e₁ : α' = α + -c * e := by rw [e₁]; ring
  replace e₂ : a' = a - α * γ - -c * ((β + e) * γ) := by rw [e₂]; ring
  refine (ComplexEquiv.of_iso (((ofEqFunctor hw).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso (tensorComplexSingleIso _ _).symm)).trans
    (ComplexEquiv.trans ?_ (ComplexEquiv.of_iso (tensorComplexSingleIso _ _)))
  cases positive
  · have hi : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    refine (ComplexEquiv.of_iso (HomologicalComplex.doubleIsoMap
      (tensorRightFunctor (α * (β * γ)) (koszul n a e (2 * n) ha hb) ⋙ ofEqFunctor hw)
      (koszulRowChiOne n hα hβ hγ) hi (by decide)
      ((tensorRightFunctor (α * (β * γ)) (koszul n a e (2 * n) ha hb) ⋙ ofEqFunctor hw).map
        (koszulRowChiOne n hα hβ hγ)) (Iso.refl _) (Iso.refl _) (by simp)).symm).trans ?_
    refine ComplexEquiv.trans ?_ (ComplexEquiv.of_iso (HomologicalComplex.doubleIsoMap
      (tensorRightFunctor (α' * ((β + e) * γ)) (koszul n a' e (2 * n) ha' hb'))
      (koszulRowChiOne n hα' (hβ.add he) hγ) hi (by decide)
      ((tensorRightFunctor (α' * ((β + e) * γ)) (koszul n a' e (2 * n) ha' hb')).map
        (koszulRowChiOne n hα' (hβ.add he) hγ)) (Iso.refl _) (Iso.refl _) (by simp)))
    exact ComplexEquiv.double_of_homotopic _ _
      (koszulRowOneTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (-1 + n))
      (koszulRowZeroTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (n - 1))
      (homotopic_koszulRowChiOne_tensor hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂) hi
  · have hi : (ComplexShape.up ℤ).Rel 0 1 := by simp
    refine (ComplexEquiv.of_iso (HomologicalComplex.doubleIsoMap
      (tensorRightFunctor (α * (β * γ)) (koszul n a e (2 * n) ha hb) ⋙ ofEqFunctor hw)
      (koszulRowChiZero n hα hβ hγ) hi (by decide)
      ((tensorRightFunctor (α * (β * γ)) (koszul n a e (2 * n) ha hb) ⋙ ofEqFunctor hw).map
        (koszulRowChiZero n hα hβ hγ)) (Iso.refl _) (Iso.refl _) (by simp)).symm).trans ?_
    refine ComplexEquiv.trans ?_ (ComplexEquiv.of_iso (HomologicalComplex.doubleIsoMap
      (tensorRightFunctor (α' * ((β + e) * γ)) (koszul n a' e (2 * n) ha' hb'))
      (koszulRowChiZero n hα' (hβ.add he) hγ) hi (by decide)
      ((tensorRightFunctor (α' * ((β + e) * γ)) (koszul n a' e (2 * n) ha' hb')).map
        (koszulRowChiZero n hα' (hβ.add he) hγ)) (Iso.refl _) (Iso.refl _) (by simp)))
    exact ComplexEquiv.double_of_homotopic _ _
      (koszulRowZeroTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (1 - n))
      (koszulRowOneTensorIso hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂ (-1 + -n))
      (homotopic_koszulRowChiZero_tensor hα hβ hγ he hα' ha hb ha' hb' hw ht e₁ e₂) hi

end Complex

end MatrixFactorization
