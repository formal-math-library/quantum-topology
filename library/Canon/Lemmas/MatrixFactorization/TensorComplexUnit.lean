/-
The unit of the tensor product of complexes of graded factorizations.
-/
import Canon.Lemmas.MatrixFactorization.TensorUnit
import Canon.Lemmas.MatrixFactorization.TensorComplexIso
import Canon.Lemmas.MatrixFactorization.ExclusionComplex

/-!
# The unit of the tensor product of complexes of graded factorizations

The polynomial ring, as a factorization of `0` placed in cohomological degree `0`, is a unit for
the tensor product of complexes of graded factorizations, on either side and up to isomorphism
of complexes.
-/

open CategoryTheory

namespace MatrixFactorization

open GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ : MvPolynomial ι ℚ}

/-- The right unitor `X ⊗ R ≅ X` of the tensor product of complexes of graded factorizations,
`R` being the polynomial ring in cohomological degree `0`.  Both sides are seen as complexes of
factorizations of a potential `w` equal to `w₁ + 0` and to `w₁`. -/
noncomputable def tensorComplexRightUnitor (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (h : w₁ + 0 = w) (h' : w₁ = w) :
    tensorComplexOfEq X (singleComplex (tensorUnit ι n)) h ≅
      ((ofEqFunctor h').mapHomologicalComplex (ComplexShape.up ℤ)).obj X :=
  ((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (tensorComplexSingleIso X (tensorUnit ι n)).symm ≪≫
    HomologicalComplex.Hom.isoOfComponents (fun k => tensorRightUnitor (X.X k) h h')
      (fun k k' _ => (tensorRightUnitor_hom_naturality (X.d k k') h h').symm)

/-- The left unitor `R ⊗ X ≅ X` of the tensor product of complexes of graded factorizations:
the braiding followed by the right unitor. -/
noncomputable def tensorComplexLeftUnitor (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (h : 0 + w₁ = w) (h' : w₁ = w) :
    tensorComplexOfEq (singleComplex (tensorUnit ι n)) X h ≅
      ((ofEqFunctor h').mapHomologicalComplex (ComplexShape.up ℤ)).obj X :=
  tensorComplexComm (singleComplex (tensorUnit ι n)) X h ((add_zero w₁).trans h') ≪≫
    tensorComplexRightUnitor X ((add_zero w₁).trans h') h'

end MatrixFactorization
