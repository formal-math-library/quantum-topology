import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Operations
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Tensor products of complexes of graded factorizations

The inclusions of the summands of a direct sum of graded factorizations and the homomorphism out
of a direct sum with given components; the tensor product of two cochain complexes of graded
factorizations over the same polynomial ring, a complex of factorizations of the sum of the two
potentials.
-/

open CategoryTheory

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {J : Type} [DecidableEq J]
  (F : J → GradedFactorization ι n w)

/-- The inclusion of a summand into a direct sum of graded factorizations. -/
noncomputable def directSumι (j : J) : F j ⟶ directSum F :=
  ⟨(DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j),
    isGradedMap_lsingle F j, LinearMap.ext fun x => by
      show DFinsupp.single j ((F j).d x)
        = DFinsupp.mapRange.linearMap (fun j => (F j).d) (DFinsupp.single j x)
      simp⟩

/-- The homomorphism out of a direct sum of graded factorizations with given components. -/
noncomputable def directSumDesc {N : GradedFactorization ι n w} (φ : ∀ j, F j ⟶ N) :
    directSum F ⟶ N :=
  ⟨DFinsupp.lsum ℕ fun j => (φ j).1, isGradedMap_lsum F (fun j => (φ j).1) (fun j => (φ j).2.1),
    DFinsupp.lhom_ext fun j x => by
      show DFinsupp.lsum ℕ (fun j => (φ j).1)
          (DFinsupp.mapRange.linearMap (fun j => (F j).d) (DFinsupp.single j x))
        = N.d (DFinsupp.lsum ℕ (fun j => (φ j).1) (DFinsupp.single j x))
      rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single, DFinsupp.lsum_single,
        DFinsupp.lsum_single]
      exact LinearMap.congr_fun (φ j).2.2 x⟩

/-- The inclusion of a summand is the inclusion of the underlying modules. -/
theorem directSumι_apply (j : J) (x : (F j).carrier) :
    (directSumι F j).1 x = DFinsupp.single j x :=
  rfl

/-- The homomorphism out of a direct sum takes an element of a summand to its image under the
corresponding component. -/
theorem directSumDesc_single {N : GradedFactorization ι n w} (φ : ∀ j, F j ⟶ N) (j : J)
    (x : (F j).carrier) : (directSumDesc F φ).1 (DFinsupp.single j x) = (φ j).1 x :=
  DFinsupp.lsum_single (S := ℕ) (fun j => (φ j).1) j x

/-- The homomorphism out of a direct sum with given components restricts to each component. -/
theorem directSumι_desc {N : GradedFactorization ι n w} (φ : ∀ j, F j ⟶ N) (j : J) :
    directSumι F j ≫ directSumDesc F φ = φ j :=
  Subtype.ext (LinearMap.ext fun x => directSumDesc_single F φ j x)

/-- Two homomorphisms out of a direct sum are equal when they agree on every summand. -/
theorem directSum_hom_ext {N : GradedFactorization ι n w} {f g : directSum F ⟶ N}
    (h : ∀ j, directSumι F j ≫ f = directSumι F j ≫ g) : f = g :=
  Subtype.ext (DFinsupp.lhom_ext fun j x => LinearMap.congr_fun (congrArg Subtype.val (h j)) x)

end GradedFactorization

section tensorComplex

open GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
  (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)

/-- The summand `Xⁱ ⊗ Yʲ`, for `i + j = k`, of the term of degree `k` of the tensor product of
two complexes of graded factorizations. -/
noncomputable abbrev tensorComplexSummand (k : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = k}) :
    GradedFactorization ι n (w₁ + w₂) :=
  (X.X p.1.1).tensor (Y.X p.1.2)

/-- The term of degree `k` of the tensor product of two complexes of graded factorizations: the
direct sum of the `Xⁱ ⊗ Yʲ` with `i + j = k`. -/
noncomputable abbrev tensorComplexX (k : ℤ) : GradedFactorization ι n (w₁ + w₂) :=
  directSum (tensorComplexSummand X Y k)

/-- The differential of the tensor product of two complexes of graded factorizations: on the
summand `Xⁱ ⊗ Yʲ` it is `d ⊗ 1`, into `Xⁱ⁺¹ ⊗ Yʲ`, plus `(-1)ⁱ (1 ⊗ d)`, into `Xⁱ ⊗ Yʲ⁺¹`. -/
noncomputable def tensorComplexD (k : ℤ) : tensorComplexX X Y k ⟶ tensorComplexX X Y (k + 1) :=
  directSumDesc (tensorComplexSummand X Y k) fun p =>
    tensorMap (X.d p.1.1 (p.1.1 + 1)) (𝟙 (Y.X p.1.2)) ≫
        directSumι (tensorComplexSummand X Y (k + 1))
          ⟨(p.1.1 + 1, p.1.2), by
            have := p.2
            simp only
            omega⟩
      + (p.1.1.negOnePow : ℤ) • (tensorMap (𝟙 (X.X p.1.1)) (Y.d p.1.2 (p.1.2 + 1)) ≫
        directSumι (tensorComplexSummand X Y (k + 1))
          ⟨(p.1.1, p.1.2 + 1), by
            have := p.2
            simp only
            omega⟩)

/-- The differential of the tensor product on the summand `Xⁱ ⊗ Yʲ`. -/
theorem directSumι_tensorComplexD (k i j : ℤ) (h : i + j = k) :
    directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩ ≫ tensorComplexD X Y k
      = tensorMap (X.d i (i + 1)) (𝟙 (Y.X j)) ≫
          directSumι (tensorComplexSummand X Y (k + 1)) ⟨(i + 1, j), by omega⟩
        + (i.negOnePow : ℤ) • (tensorMap (𝟙 (X.X i)) (Y.d j (j + 1)) ≫
          directSumι (tensorComplexSummand X Y (k + 1)) ⟨(i, j + 1), by omega⟩) :=
  directSumι_desc _ _ _

/-- The differential of the tensor product of two complexes squares to zero. -/
theorem tensorComplexD_comp (k : ℤ) : tensorComplexD X Y k ≫ tensorComplexD X Y (k + 1) = 0 := by
  refine directSum_hom_ext _ fun p => ?_
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only at h
  rw [← Category.assoc, directSumι_tensorComplexD, Preadditive.add_comp, Category.assoc,
    Preadditive.zsmul_comp, Category.assoc, directSumι_tensorComplexD,
    directSumι_tensorComplexD, Preadditive.comp_add, Preadditive.comp_add,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, ← tensorMap_comp, ← tensorMap_comp, ← tensorMap_comp,
    ← tensorMap_comp, X.d_comp_d, Y.d_comp_d, tensorMap_zero_left, tensorMap_zero_right,
    Category.id_comp, Category.comp_id, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero,
    zero_add]
  simp only [Category.id_comp, Category.comp_id, Int.negOnePow_succ, Units.val_neg, neg_smul,
    smul_zero, add_zero, neg_add_cancel]

/-- The tensor product of two cochain complexes of graded factorizations of `w₁` and of `w₂` over
the same polynomial ring: the cochain complex of graded factorizations of `w₁ + w₂` whose term of
degree `k` is the direct sum of the `Xⁱ ⊗ Yʲ` with `i + j = k`, with differential
`d ⊗ 1 + (-1)ⁱ (1 ⊗ d)` on `Xⁱ ⊗ Yʲ`.

See more: khovanov-functor-valued-tangles p.21
See more: khovanov-rozansky-matrix-factorizations-i p.82
See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-functor-valued-tangles p.21 -/
noncomputable def tensorComplex : CochainComplex (GradedFactorization ι n (w₁ + w₂)) ℤ :=
  CochainComplex.of (tensorComplexX X Y) (tensorComplexD X Y) (tensorComplexD_comp X Y)

/-- The term of degree `k` of the tensor product of two complexes. -/
theorem tensorComplex_X (k : ℤ) : (tensorComplex X Y).X k = tensorComplexX X Y k :=
  rfl

/-- The differential of the tensor product of two complexes, from degree `k` to degree `k + 1`. -/
theorem tensorComplex_d (k : ℤ) : (tensorComplex X Y).d k (k + 1) = tensorComplexD X Y k :=
  CochainComplex.of_d (tensorComplexX X Y) (tensorComplexD X Y) k

end tensorComplex

end MatrixFactorization
