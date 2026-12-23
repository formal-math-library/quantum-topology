import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ClassifyingGmClasses
import Canon.MainEquivalence.LinePrestack

/-!
# Classes of lines

A class on the prestack of lines gives one on every prestack with a line: its inverse image along
the morphism of the line.  The coefficients come from the point, so classes of inverse images are
the inverse images of the classes.

## Main definitions

* `LanglandsStatement.StackLine.lineClass`: the class of a line on a prestack.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RK1 ClassicalLanglands

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L)
  {Z : ClassicalPrestack k}

/-- **The class of a line**: the inverse image of a class on the prestack of lines. -/
def lineClass (M : StackLine Z) : unitSheaf Z.deRham ⟶ (hoPullback (toPoint Z.deRham)).obj L :=
  pointClassPullback (ClassicalPrestack.deRhamMap M.toLines) c

/-- Isomorphic lines have equal classes. -/
theorem lineClass_eq_of_iso {M N : StackLine Z} (e : Iso M N) : M.lineClass c = N.lineClass c :=
  pointClassPullback_eq_of_iso e.toLines c

end LanglandsStatement.StackLine

end
