import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Other.Proofs.Lemmas.Category.FSIndicator.Rotation

/-!
# The self-loop of a half-braiding

In the study of the generalized Frobenius–Schur indicators an object `X` of the Drinfeld centre is
closed up through the inverse of its own half-braiding. The result is the inverse of the twist of
`X` in the centre, for the twist that belongs to the pivotal structure.
-/

universe v u

namespace Published3.Links.SelfLoop

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- The self-loop of an object of the Drinfeld centre is the inverse of its twist: the twist of the
braided category `Z(C)` with the pivotal structure induced by that of `C`. The two notions of a
pivotal structure on `C` are given by the same isomorphisms. -/
theorem selfLoop_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategoryB C] [Canon.PivotalCategory C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = pivotalIso X) (X : DrinfeldCenter C) :
    Canon.FSRotation.selfLoop (show Center C from X).2 = (DrinfeldCenter.forget C).map
      ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app X) := by
  rw [DrinfeldCenter.forget_map_pivotalTwist_inv_app, Pivotal.leftPartialTrace,
    PivotalCategoryB.leftDualPairing_coevaluation, ← hp]
  rfl

end Published3.Links.SelfLoop
