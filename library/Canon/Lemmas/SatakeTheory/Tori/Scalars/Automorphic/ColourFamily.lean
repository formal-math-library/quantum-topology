import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistTransport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.PointChange
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.MiddleOperation

/-!
# Sheaves on the automorphic spaces when scalars are colours

Chains over an operation whose scalars are base colours are those over the operation with a further
label of the module, as only base colours and scalars are new in either.  So sheaves over operators
with a further label are read as sheaves over the operators whose scalars are colours.

## Main definitions

* `SatakeTheory.ColourPoints`: maps of the spaces of chains.
* `SatakeTheory.ColourPoints.family`: the map of the families of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- The middle operations before those with a further label. -/
def middleToLabelOn : ObjectProperty.ι ColourScalarOperation.IsNoScalar.{u} ⋙ middleOperation ⟶
    ObjectProperty.ι ColourScalarOperation.IsNoScalar ⋙
      KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd where
  app κ := ColourScalarOperation.middleToLabel κ.property
  naturality _ _ f := ColourScalarOperation.middleToLabel_naturality f.hom _ _

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- A map from the spaces over operations whose scalars are colours to those with a further label of
the module. -/
abbrev ColourPoints (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) : Type (u + 1) :=
  PointChange (globalOperations χ hχ) (globalAlgebras χ hχ) middleToColours middleToLabelOn

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **Sheaves over operators with a further label of the module**, as those over the operators whose
scalars are colours. -/
def ColourPoints.family (c : ColourPoints χ hχ) :
    pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k)) ⟶ globalHeckeSheaves χ hχ :=
  correspondenceFamily.span labelPositions (moduleFamilyProj k) c.map c.map_operation c.map_base

end SatakeTheory

end
