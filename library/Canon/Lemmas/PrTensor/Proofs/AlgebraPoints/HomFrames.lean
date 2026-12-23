/-
The frames of the spaces of morphisms of triple and quadruple simplicial spaces.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MorphismDiagrams

/-!
# Frames of spaces of morphisms

The spaces of morphisms of a triple simplicial space, and those of morphisms between morphisms of a
quadruple one, keep the last two directions.  Their points have length one in the other directions.

## Main definitions

* `PrTensor.AlgebraPoints.homFrame`: the frame of a space of morphisms.
* `PrTensor.AlgebraPoints.homHomFrame`: the frame of a space of morphisms between morphisms.
-/

universe u

open CategoryTheory Simplicial Canon.MultiSimplicialSpace
open Canon (MultiSimplicialSpace)

namespace PrTensor.AlgebraPoints

/-- The names of the entries for the space of morphisms between two objects. -/
def homFrame {X : MultiSimplicialSpace.{u} 3} (x y : X.Object) :
    Frame (n := 1) ((CellSpace.refl X).hom x y).index fun _ => ⦋1⦌ where
  algebra := NatIso.ofComponents (fun l => Pi.isoMk fun i => match i with
      | 0 => Iso.refl ⦋1⦌) fun f => funext fun i => match i with
    | 0 => rfl
  map := NatIso.ofComponents fun l => Iso.refl _
  chain := NatIso.ofComponents fun l => Iso.refl _

/-- The names of the entries for the space of morphisms between two morphisms. -/
def homHomFrame {X : MultiSimplicialSpace.{u} 4} {x y : X.Object} (f g : (Hom x y).Object) :
    Frame (n := 2) (((CellSpace.refl X).hom x y).hom f g).index fun _ => ⦋1⦌ where
  algebra := NatIso.ofComponents (fun l => Pi.isoMk fun i => match i with
      | 0 => Iso.refl ⦋1⦌
      | 1 => Iso.refl ⦋1⦌) fun f => funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
  map := NatIso.ofComponents fun l => Iso.refl _
  chain := NatIso.ofComponents fun l => Iso.refl _

end PrTensor.AlgebraPoints
