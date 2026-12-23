import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix
import Canon.Published3.TensorCat.OpenHopfLink
import Canon.TensorCat.PivotalTwist

/-!
# A loop around a strand in a braided pivotal category

In a braided category with a pivotal structure `ψ`, the scalar by which a loop coloured `Y` acts on
an object `X` with scalar endomorphisms, `Canon.loopScalar k X Y`, is the official scalar
`Published3.openHopfScalar` for the twist of `ψ`. The morphisms behind the two scalars, and the
partial traces that define them, agree as well.

## Main results

* `Published3.Links.OpenHopfLink.pivotalEvaluation_eq`: the evaluations `X ⊗ Xᘁ ⟶ 𝟙`.
* `Published3.Links.OpenHopfLink.rightPartialTrace_eq`: the partial traces.
* `Published3.Links.OpenHopfLink.loopScalar_eq`: the scalars.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.OpenHopfLink

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.PivotalCategory C]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` of a pivotal structure on a braided category is the one made with
the braiding and the twist of the pivotal structure. -/
theorem pivotalEvaluation_eq (X : C) :
    Canon.pivotalEvaluation X = ModifiedTrace.twistedEvaluation (TensorCat.pivotalTwist C
      Canon.PivotalCategory.pivotalIso Canon.PivotalCategory.pivotalIso_naturality) X := by
  rw [ModifiedTrace.twistedEvaluation, ← TensorCat.drinfeldMorphism_whiskerRight_comp_evaluation,
    ← comp_whiskerRight_assoc, Canon.pivotalEvaluation]
  simp [TensorCat.pivotalTwist]

/-- The right partial traces of a pivotal structure on a braided category are those of its
twist. -/
theorem rightPartialTrace_eq (W : C) {X Y : C} (f : X ⊗ W ⟶ Y ⊗ W) :
    Canon.rightPartialTrace W f = ModifiedTrace.rightPartialTrace (TensorCat.pivotalTwist C
      Canon.PivotalCategory.pivotalIso Canon.PivotalCategory.pivotalIso_naturality) W f := by
  rw [Canon.rightPartialTrace, ModifiedTrace.rightPartialTrace, pivotalEvaluation_eq]

/-- **The scalar of a loop coloured `Y` around `X`** is the official scalar of the open Hopf link
for the twist of the pivotal structure, for every object `X` whose endomorphisms are the scalars. -/
theorem loopScalar_eq (k : Type w) [Field k] [Preadditive C] [Linear k C] (X Y : C)
    [Canon.HasScalarEnd_o k X] :
    Canon.loopScalar k X Y = openHopfScalar k (TensorCat.pivotalTwist C
      Canon.PivotalCategory.pivotalIso Canon.PivotalCategory.pivotalIso_naturality) Y X := by
  rw [Canon.loopScalar, rightPartialTrace_eq, TensorCat.otherEndScalar_eq]
  rfl

end Published3.Links.OpenHopfLink
