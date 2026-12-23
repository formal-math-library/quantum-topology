import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Lift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Dense

/-!
# Summands of linear Gray categories over a braided category

## Main definitions

* `summands`: linear Gray categories of summands, with their central functors.
* `summandsInclusion`: the inclusion.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories (Summand)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

theorem isAdditivelyDense_inclusion (D : LinearGrayCat.{w, u} k ι) :
    IsAdditivelyDense (Summand.inclusion.app D) :=
  (Summand.isDenseEmbedding_inclusion D).isAdditivelyDense

/-- The linear Gray categories of summands, with their central functors. -/
noncomputable def summands : CentralCat.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E :=
  centralLift Summand.inclusion isAdditivelyDense_inclusion

/-- The inclusion in the summands. -/
noncomputable def summandsInclusion : 𝟭 (CentralCat.{w, u} k ι E) ⟶ summands :=
  centralLiftInclusion Summand.inclusion isAdditivelyDense_inclusion

end FurtherProofs.MultifusionClassification
