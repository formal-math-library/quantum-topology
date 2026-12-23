import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraColimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyValues

/-!
# The underlying objects of a bimodule

A composite algebra of the shape `([1], …, [1])` has values at the letters, the maps from the
corolla to this shape.  Those that do not lie over an end of the last direction are its underlying
objects, as an arrow between the two algebras at the ends.  For a bimodule in one direction this is
one object.

## Main definitions

* `Supplements.CrossingLetter n`: the letters that do not lie over an end.
* `Supplements.underlyingObjects p`: the values of composite algebras at these letters.
* `Supplements.PointedMorita.familyIso`, `Supplements.PointedMorita.underlyingObjects`: the
  same for the simplicial infinity-category of a Morita category.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.CompositeAlgebra

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- The letters of the shape `([1], …, [1])` that lie over neither end of the last direction. -/
def CrossingLetter (n : ℕ) : Type :=
  {c : DeltaN.corolla.{u} n ⟶ DeltaN.of.{u} ((lastShape n).obj ⦋1⦌) //
    ∀ (i : Fin 2) (c' : DeltaN.corolla.{u} n ⟶ DeltaN.of.{u} ((lastShape n).obj ⦋0⦌)),
      c' ≫ (DeltaN.lift.{u} n).map ((lastShape n).map (SimplexCategory.δ i)) ≠ c}

/-- **The underlying objects** of the composite algebras of the shape `([1], …, [1])`: their values
at the letters that lie over neither end. -/
def underlyingObjects {C : SSet.{u}} (p : C ⟶ NDelta.{u} n) :
    (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) ⟶
      ∏ᶜ fun _ : CrossingLetter.{u} n => (deltaUnderlying n p : SSet.{u}) :=
  Pi.lift fun c => compositeValue p _ (corollaVertex c.1).1

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

/-- The simplicial infinity-category of a Morita category consists of the composite algebras. -/
def familyIso : lastFamily (P.plain.obj (1 : ℕ)) ≅
    (lastShape n).op ⋙ h.isMonoidalFibration.compositeFamily hn (1 : ℕ) :=
  (P.exists_family_iso_diagrams h hn).choose_spec.choose

/-- **The underlying objects** of the arrows of a Morita category. -/
def underlyingObjects : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ ⟶
    ∏ᶜ fun _ : CrossingLetter.{u} n =>
      (deltaUnderlying n (deltaPower.proj q n (1 : ℕ)) : SSet.{u}) :=
  (P.familyIso h hn).hom.app (op ⦋1⦌) ≫
    Supplements.underlyingObjects (deltaPower.proj q n (1 : ℕ))

end PointedMorita

end Supplements

end
