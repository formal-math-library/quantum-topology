import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours

/-!
# A chosen triangulated structure on every monoidal homotopy category of sheaves

A triangulated structure on the monoidal homotopy category of sheaves of every prestack, and of
shift compatibilities of every pullback, for use as local instances where only their existence
matters.

## Main definitions and results

* `LanglandsSpectral.RankOne.chosenColours`, with the structures it gives;
* `LanglandsSpectral.RankOne.isTriangulated_pullbackColourMap`.
-/

universe u

open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k)

/-- The chosen structure. -/
def chosenColours : TriangulatedColours hm Y :=
  (nonempty_triangulatedColours hm Y).some

/-- The chosen additive structure. -/
@[reducible] def preadditiveColours : Preadditive (ColoursQCoh hm Y) :=
  (chosenColours hm Y).preadditive

/-- The chosen shift. -/
@[reducible] def hasShiftColours : HasShift (ColoursQCoh hm Y) ℤ :=
  (chosenColours hm Y).hasShift

attribute [local instance] preadditiveColours hasShiftColours

/-- The colours have a zero object. -/
theorem hasZeroObjectColours : HasZeroObject (ColoursQCoh hm Y) :=
  (chosenColours hm Y).hasZeroObject

/-- The shifts of the colours are additive. -/
theorem additiveShiftColours (n : ℤ) : (shiftFunctor (ColoursQCoh hm Y) n).Additive :=
  (chosenColours hm Y).additive_shift n

attribute [local instance] hasZeroObjectColours additiveShiftColours

/-- The chosen triangles. -/
@[reducible] def pretriangulatedColours : Pretriangulated (ColoursQCoh hm Y) :=
  (chosenColours hm Y).pretriangulated

/-- The tensor product of colours is additive in each variable. -/
theorem monoidalPreadditiveColours : MonoidalPreadditive (ColoursQCoh hm Y) :=
  (chosenColours hm Y).monoidalPreadditive

attribute [local instance] pretriangulatedColours

/-- Tensoring on the left commutes with the chosen shift. -/
@[reducible] def commShiftLeftColours (X : ColoursQCoh hm Y) : (tensorLeft X).CommShift ℤ :=
  (chosenColours hm Y).commShiftLeft X

/-- Tensoring on the right commutes with the chosen shift. -/
@[reducible] def commShiftRightColours (X : ColoursQCoh hm Y) :
    (MonoidalCategory.tensorRight X).CommShift ℤ :=
  (chosenColours hm Y).commShiftRight X

attribute [local instance] commShiftLeftColours commShiftRightColours

/-- Tensoring on the left preserves triangles of colours. -/
theorem isTriangulatedLeftColours (X : ColoursQCoh hm Y) : (tensorLeft X).IsTriangulated :=
  (chosenColours hm Y).isTriangulated_left X

/-- Tensoring on the right preserves triangles of colours. -/
theorem isTriangulatedRightColours (X : ColoursQCoh hm Y) :
    (MonoidalCategory.tensorRight X).IsTriangulated :=
  (chosenColours hm Y).isTriangulated_right X

variable {Y} {X : Prestack k} (f : X ⟶ Y)

/-- A compatibility of pullback with the chosen shifts. -/
@[reducible] def commShiftPullback : (pullbackColourMap hm f).CommShift ℤ :=
  (TriangulatedColours.exists_isTriangulated_pullback hm Y f (chosenColours hm Y)
      (chosenColours hm X)).choose

attribute [local instance] commShiftPullback

/-- Pullback is exact for the chosen structures. -/
theorem isTriangulated_pullbackColourMap : (pullbackColourMap hm f).IsTriangulated :=
  (TriangulatedColours.exists_isTriangulated_pullback hm Y f (chosenColours hm Y)
      (chosenColours hm X)).choose_spec

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
