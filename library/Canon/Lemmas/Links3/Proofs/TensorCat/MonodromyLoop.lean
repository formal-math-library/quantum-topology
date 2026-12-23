import Canon.Lemmas.Links3.Proofs.TensorCat.OpenHopfLink
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.SlideTrace

/-!
# The closed double braiding is the open Hopf link

In a braided category with a pivotal structure the double braiding of `Z` with `Y`, closed up on
`Y`, is a strand coloured `Z` with a circle coloured `Y` around it: the official open Hopf link, for
the twist of the pivotal structure.

## Main result

* `Published3.Links.MonodromyLoop.monodromyLoop_eq`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.MonodromyLoop

/-- **The closed double braiding** of `Z` with `Y` is the open Hopf link of the circle `Y` around
the strand `Z`. -/
theorem monodromyLoop_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Canon.PivotalCategory C] (Y Z : C) :
    Canon.DrinfeldCenter.monodromyLoop Y Z = openHopfLink (TensorCat.pivotalTwist C
      Canon.PivotalCategory.pivotalIso Canon.PivotalCategory.pivotalIso_naturality) Y Z :=
  OpenHopfLink.rightPartialTrace_eq _ _

end Published3.Links.MonodromyLoop
