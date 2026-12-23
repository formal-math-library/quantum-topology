import Canon.Lemmas.Links3.Proofs.TensorCat.OpenHopfLink
import Canon.Other.Proofs.Lemmas.Category.Meridian

/-!
# Meridians as partial traces

In a braided category with a pivotal structure a loop coloured by `W`, with an endomorphism on it,
around a strand coloured by `V` is an endomorphism of `V`. It is the official right partial trace,
for the twist of the pivotal structure, of the double braiding with the endomorphism.

## Main results

* `Published3.Links.Meridian.meridian_eq`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.Meridian

/-- **Meridians.** The loop coloured by `W` and decorated by `e` around a strand coloured by `V` is
the official right partial trace over `W` of the double braiding of `V` and `W` followed by `e`. -/
theorem meridian_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Canon.PivotalCategory C] (W : C) (e : W ⟶ W) (V : C) :
    Canon.meridian W e V = ModifiedTrace.rightPartialTrace (TensorCat.pivotalTwist C
      Canon.PivotalCategory.pivotalIso Canon.PivotalCategory.pivotalIso_naturality) W
        ((β_ V W).hom ≫ (β_ W V).hom ≫ V ◁ e) := by
  rw [Canon.meridian, OpenHopfLink.rightPartialTrace_eq,
    BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]

end Published3.Links.Meridian
