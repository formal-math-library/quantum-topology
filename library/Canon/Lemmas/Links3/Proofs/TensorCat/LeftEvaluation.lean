/-
The evaluation and the coevaluation of the opposite duality of a ribbon category.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.ModifiedTrace
import Canon.Other.Proofs.QuantumInvariant.SignedObject

/-!
# The second duality of a ribbon category

`Canon.RibbonCategory.leftEvaluation` belongs to a ribbon category whose twist is part of an
instance, `ModifiedTrace.twistedEvaluation` takes the twist as an argument.  They are one morphism
`X ⊗ Xᘁ ⟶ 𝟙_ C`, whichever of the two ways the ribbon category is given.

## Main results

* `Published3.Links.leftEvaluation_eq`: the evaluation of a ribbon category.
* `Published3.Links.twistedEvaluation_eq`: the evaluation of a ribbon twist.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C` of a ribbon category is the official one for its twist. -/
theorem leftEvaluation_eq [Canon.RibbonCategory C] (X : C) :
    Canon.RibbonCategory.leftEvaluation X =
      ModifiedTrace.twistedEvaluation (TensorCat.otherTwist C) X := rfl

/-- The coevaluation `𝟙_ C ⟶ Xᘁ ⊗ X` of a ribbon category is the official one for its twist. -/
theorem leftCoevaluation_eq [Canon.RibbonCategory C] (X : C) :
    Canon.RibbonCategory.leftCoevaluation X =
      ModifiedTrace.twistedCoevaluation (TensorCat.otherTwist C) X := rfl

/-- The official evaluation for a ribbon twist `θ` is that of the ribbon category of `θ`. -/
theorem twistedEvaluation_eq (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ) (X : C) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ModifiedTrace.twistedEvaluation θ X = Canon.RibbonCategory.leftEvaluation X := rfl

end Published3.Links
