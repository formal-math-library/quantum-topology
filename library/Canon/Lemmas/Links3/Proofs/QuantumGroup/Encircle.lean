/-
Encircling a weight module of the unrolled quantum group is the open Hopf link.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyEncircle
import Canon.Published3.TensorCat.OpenHopfLink

/-!
# Encircling by a trivial circle

In a ribbon category the right partial trace of the pivotal structure is the official one of the
twist. So the endomorphism `Canon.UnrolledWeightModule.encircle U W` of a weight module `W` of the
unrolled quantum group, given by a circle coloured `U` around a strand coloured `W`, is the open
Hopf link of the ribbon category of weight modules.

## Main results

* `Published3.Links.Encircle.rightPartialTrace_eq`: the right partial traces of a ribbon category.
* `Published3.Links.Encircle.encircle_eq_openHopfLink`: encircling is the open Hopf link.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.Encircle

/-- The right partial trace of the pivotal structure of a ribbon category is the official one of its
twist. -/
theorem rightPartialTrace_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Canon.RibbonCategory C] {X Y : C} (W : C) (f : X ⊗ W ⟶ Y ⊗ W) :
    Canon.rightPartialTrace W f =
      ModifiedTrace.rightPartialTrace (TensorCat.otherTwist C) W f := by
  rw [Canon.rightPartialTrace, Canon.pivotalEvaluation_eq]
  rfl

/-- **Encircling is the open Hopf link.** The endomorphism of a weight module `W` given by a circle
coloured `U` around `W` is the open Hopf link of the ribbon category of weight modules. -/
theorem encircle_eq_openHopfLink {r : ℕ} [r.AtLeastTwo] (U W : Canon.UnrolledWeightModule r) :
    Canon.UnrolledWeightModule.encircle U W =
      openHopfLink (TensorCat.otherTwist (Canon.UnrolledWeightModule r)) U W :=
  rightPartialTrace_eq U _

end Published3.Links.Encircle
