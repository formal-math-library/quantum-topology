import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType

/-!
# The cohomology of coefficients

The coefficient of a half-twisted crystal at a type is a complex of modules over differential
operators. Its cohomology is a functor to groups.

## Main definitions

* `MainEquivalence.CoefficientDatum.cohomology`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence.CoefficientDatum

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} (D : CoefficientDatum π j L) [Algebra.Smooth k D.type.algebra]

/-- **The cohomology of the coefficient** of half-twisted crystals on an atlas. -/
def cohomology (b : BundlesOfType X π D.type)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))] (m : ℤ) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤ AddCommGrpCat.{u} :=
  D.coefficient b ⋙ DerivedCategory.homologyFunctor _ m ⋙ forget₂ _ AddCommGrpCat.{u}

end MainEquivalence.CoefficientDatum

end
