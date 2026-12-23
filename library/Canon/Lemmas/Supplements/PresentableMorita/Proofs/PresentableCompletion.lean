import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Complete
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafObjects

/-!
# Presentable algebras with points are complete

The Morita category of algebras with two compatible multiplications among presentable
infinity-categories, with points, needs no completion.

## Main result

* `Supplements.PresentableMorita.isWeakEquivalence_completion`
-/

open CategoryTheory HigherCat InfinityCat

namespace Supplements.PresentableMorita

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}}

/-- **Presentable algebras with points need no completion.** -/
theorem isWeakEquivalence_completion (hT : IsOpposite T) (P : PresentableMorita S T) (K) :
    IsWeakEquivalence (P.completion.app K) :=
  P.isWeakEquivalence_sourceCompletion (S.isPointing hT) one_le_two
    (fun _ hK hK' => isCompatibleWithColimitsOfShape_of_prLTensor
      S.isSymmetricMonoidal.isCoCartesianFibration S.isEquivalence S.comp_proj hK hK') _ K

end Supplements.PresentableMorita
