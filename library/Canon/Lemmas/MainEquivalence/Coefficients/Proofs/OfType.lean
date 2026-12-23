import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.MainEquivalence.FreeAtlas

/-!
# Coefficients of half-twisted crystals

The coefficient of a crystal for a family of bundles `V` and a function on the bundles of type `V`
is its integral over a free atlas of these bundles, against the exponential of the function. It is
a complex of modules over the operators of the base of `V`.

## Main definitions

* `MainEquivalence.CoefficientDatum.coefficient`: the coefficient.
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

/-- **The coefficient of half-twisted crystals** on an atlas. -/
def coefficient (b : BundlesOfType X π D.type)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))] :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k D.type.algebra)) :=
  ofHalfTwisted L ⋙ Joint.coefficient (D.point.obj b) (b.hom.map ≫ D.toPoint b).hom
    (D.toPoint b (D.function b))

end MainEquivalence.CoefficientDatum

end
