import Canon.Lemmas.HigherCat.Proofs.AlgGammaLastComplete
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.KeptEndomorphisms
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection

/-!
# The 2-endomorphisms in the Morita categories of algebras with points

Composite algebras, with or without points, are complete in the direction of their maps.  So their
2-endomorphisms are the same in the Morita categories, where they are completed.

## Main results

* `Supplements.PointedMorita.isWeakEquivalence_twoEndomorphismFamilies`
-/

universe u

open Opposite HigherCat InfinityCat

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w 2)

/-- **The 2-endomorphisms of algebras do not change under completion.** -/
theorem isWeakEquivalence_twoEndomorphismFamilies (h : IsPointing q w) (x K) :
    IsWeakEquivalence (((twoEndomorphismFamilies.postcomp (P.sourceCompletion.app (1 : ℕ))
      (P.targetCompletion.app (1 : ℕ)) (congrArg (fun t => t.app (1 : ℕ)) P.comp_functor).symm).app
        x).app K) :=
  isWeakEquivalence_postcomp_of_isCompletion _ (P.isCompletion_source _) (P.isCompletion_target _)
    (fun _ => isCompleteSegalSpace_slice_last_underlyingSegal 2 _
      (P.isCompleteSegalSpace_slice_last h _) _)
    (fun _ => IsAlgGamma.isCompleteSegalSpace_slice_last_underlyingSegal ⟨_, P.isEmbedding_plainι⟩
      h.isSymmetricMonoidal one_le_two h.hasGoodRelativeTensorProducts _ _) x K

end Supplements.PointedMorita
