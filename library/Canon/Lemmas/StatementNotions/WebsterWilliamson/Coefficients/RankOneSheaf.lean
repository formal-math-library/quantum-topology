import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.StatementNotions.WebsterWilliamson.Charts.RationalComplex

/-!
# Constant sheaves of rank one

## Main definitions

* `WebsterWilliamson.rankOneSheaf S F u`: the constant sheaf of rank one on which the geometric
  Frobenius automorphism acts by the unit `u`.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The constant sheaf of rank one on a quotient stack on which the geometric Frobenius automorphism
acts by the unit `u`. -/
def rankOneSheaf (u : (IntegerRing E)ˣ) : RationalComplex S F E :=
  (ofLattice _ _ _).obj ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅),
      (isConstructible_quotients ℓ _ ∅).constructibleComplex⟩

end WebsterWilliamson
