import Canon.Lemmas.HigherCat.Proofs.AlgGammaLastComplete
import Canon.Lemmas.HigherCat.Proofs.CompletionTruncation
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.GoodTensorProducts

/-!
# The Morita categories of spaces without maps of bimodules

The composite algebras in spaces are complete in the direction of the maps of bimodules.  So the
Morita category of algebras in spaces, with these maps discarded, is the completion of the fold
Segal space of composite algebras with the maps discarded.  The same is true for pointed spaces.

## Main results

* `Supplements.MoritaPair.isCompletion_sourceCompletion`
* `Supplements.MoritaPair.isCompletion_targetCompletion`
-/

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace Supplements.MoritaPair

variable {n : ℕ} (P : MoritaPair n)

/-- The completion of the composite algebras in pointed spaces stays one when the maps of bimodules
are discarded. -/
theorem isCompletion_sourceCompletion (hn : 1 ≤ n) (k : SegalGamma) :
    IsCompletion ((NUpleSimplicialSpace.truncation n 1).map (P.sourceCompletion.app k)) :=
  (P.isCompletion_source k).truncation fun _ =>
    IsAlgGamma.isCompleteSegalSpace_slice_last_underlyingSegal
      ⟨P.pointedι, P.isEmbedding_pointedι⟩ SpacesTimes.isPointedObjects_memberProduct.1 hn
      (fun _ _ => PointedTimes.hasGoodRelativeTensorProducts) k _

/-- The completion of the composite algebras in spaces stays one when the maps of bimodules are
discarded. -/
theorem isCompletion_targetCompletion (hn : 1 ≤ n) (k : SegalGamma) :
    IsCompletion ((NUpleSimplicialSpace.truncation n 1).map (P.targetCompletion.app k)) :=
  (P.isCompletion_target k).truncation fun _ =>
    IsAlgGamma.isCompleteSegalSpace_slice_last_underlyingSegal
      ⟨P.plainι, P.isEmbedding_plainι⟩ SpacesTimes.isSymmetricMonoidal_proj hn
      (fun _ _ => SpacesTimes.hasGoodRelativeTensorProducts) k _

end Supplements.MoritaPair
