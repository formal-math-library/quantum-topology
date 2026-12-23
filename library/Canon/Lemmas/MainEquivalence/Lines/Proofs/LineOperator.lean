import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClass

/-!
# Multiplication with the class of a line

The class of a line on a prestack is a morphism from the unit of the monoidal homotopy category of
sheaves on its de Rham prestack.  So it acts on all sheaves, naturally.

## Main definitions

* `LanglandsStatement.StackLine.lineTwist`: the coefficients, pulled back from the point.
* `LanglandsStatement.StackLine.lineArrow`: the class as a morphism from the unit.
* `LanglandsStatement.StackLine.lineOperator`: multiplication with it.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne ClassicalLanglands MonoidalCategory

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L)
  {Z : ClassicalPrestack k}

/-- The coefficients of classes of lines, as a sheaf on a prestack. -/
abbrev lineTwist (L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) (Y : Prestack k) :
    sheafColours Y :=
  colourFromPoint (isCoCartesianFamily_moduleFamilyProj k) Y L

/-- The class of a line, as a morphism of the monoidal homotopy category. -/
def lineArrow (M : StackLine Z) : 𝟙_ (sheafColours Z.deRham) ⟶ lineTwist L Z.deRham :=
  colourClass (isCoCartesianFamily_moduleFamilyProj k) (M.lineClass c)

/-- **Multiplication with the class of a line**, on all sheaves. -/
def lineOperator (M : StackLine Z) :
    𝟭 (sheafColours Z.deRham) ⟶ tensorRight (lineTwist L Z.deRham) :=
  (rightUnitorNatIso _).inv ≫ (tensoringRight _).map (M.lineArrow c)

end LanglandsStatement.StackLine

end
