import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgesBetween

/-!
# Maps on edges between objects

A map of simplicial spaces carries the edges between two objects to the edges between their
images.

## Main definitions

* `Canon.SimplicialSpace.edgesBetweenMap`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.SimplicialSpace

variable {X Y Z : SimplicialSpace.{u}}

/-- A map on the edges between two objects. -/
def edgesBetweenMap (f : X ⟶ Y) (x y : (X _⦋0⦌) _⦋0⦌) :
    (edgesBetween x y : SSet.{u}) ⟶
      (edgesBetween ((f.app _).app _ x) ((f.app _).app _ y) : SSet.{u}) :=
  SSet.Subcomplex.lift ((edgesBetween x y).ι ≫ f.app _) (by
    rintro l _ ⟨⟨e, ⟨g₁, h₁⟩, ⟨g₀, h₀⟩⟩, rfl⟩
    exact ⟨⟨g₁, (NatTrans.naturality_apply (f.app _) g₁ x).symm.trans
        ((congrArg ((f.app _).app l) h₁).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.δ 1).op) l)
            e))⟩,
      ⟨g₀, (NatTrans.naturality_apply (f.app _) g₀ y).symm.trans
        ((congrArg ((f.app _).app l) h₀).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.δ 0).op) l)
            e))⟩⟩)

theorem edgesBetweenMap_ι (f : X ⟶ Y) (x y : (X _⦋0⦌) _⦋0⦌) :
    edgesBetweenMap f x y ≫ (edgesBetween _ _).ι = (edgesBetween x y).ι ≫ f.app _ :=
  rfl

end Canon.SimplicialSpace
