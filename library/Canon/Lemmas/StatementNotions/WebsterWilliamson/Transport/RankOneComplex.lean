import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Equivariant

/-!
# Constant complexes of rank one

## Main result

* `WebsterWilliamson.Weil.latticeComplex_rankOne`: the constant `ℓ`-adic sheaf of rank one on a
  quotient stack is an equivariant complex.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (u : (IntegerRing E)ˣ)

/-- The constant sheaf of rank one in degree zero, on charts and on the lisse-étale site. -/
noncomputable def mapRankOneIso :
    (toSystem S F (IntegerRing E)).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅)) ≅
        (Plus.singleFunctor _ 0).obj
          (Weil.constantSystem S F (scalarAut (adicQuotients ℓ _) u)) :=
  (singlePlusIso _).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso _)

theorem Weil.latticeComplex_rankOne : Weil.latticeComplex S F E
    ((Plus.singleFunctor _ 0).obj (constantSystem S F (scalarAut (adicQuotients ℓ _) u))) :=
  have : (Weil.latticeComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  (Weil.latticeComplex S F E).prop_of_iso (mapRankOneIso S F u)
    ((inverseImage_latticeComplex S F E).ge _
      (isConstructible_quotients ℓ _ ∅).constructibleComplex)

end WebsterWilliamson
