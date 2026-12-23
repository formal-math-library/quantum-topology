import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.EvaluationClasses
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClass
import Canon.Lemmas.MainEquivalence.Lines.PullbackLines

/-!
# Classes of inverse images of lines

The class of the inverse image of a line is the inverse image of its class, and the class of the
trivial line is zero.

## Main results

* `LanglandsStatement.StackLine.lineClass_pullback`: inverse images.
* `LanglandsStatement.StackLine.lineClass_trivial`: the trivial line.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Opposite InfinityCat InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1 MonoidalCategory
  AlgebraicGeometry ClassicalLanglands

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L)
  {Y Z : ClassicalPrestack k}

/-- The class of the inverse image of a line is the inverse image of its class. -/
theorem lineClass_pullback (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : StackLine Z) :
    (M.pullback F).lineClass c =
      pointClassPullback (ClassicalPrestack.deRhamMap F) (M.lineClass c) :=
  (pointClassPullback_eq_of_iso (pullbackToLines F M) c).trans
    (pointClassPullback_deRhamMap_comp F M.toLines c).symm

/-- The class of the trivial line is zero. -/
theorem lineClass_trivial (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) :
    (StackLine.trivial Z).lineClass c = 0 :=
  pointClassPullback_of_base i Z.toFinal (StackLine.trivial (ClassicalPrestack.base k)).toLines c

end LanglandsStatement.StackLine

end
