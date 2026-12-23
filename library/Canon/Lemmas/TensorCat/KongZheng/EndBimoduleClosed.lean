/-
The bimodule endofunctors with composition in the usual order form a closed bimodule.
-/
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.KongZheng.EndClosed

/-!
# Closedness of the bimodule of bimodule endofunctors, in the order of composition

The category `endCat M`, with `F ⊗ G = F ∘ G`, is the monoidal opposite of `oppositeEndCat M`,
and its centre is identified with the centre of the latter by inverting half-braidings.

* `TensorCat.FinBimodCat.isMultifusion_endCat`: it is multifusion.
* `TensorCat.FinBimodCat.isClosed_endBimodule`: for indecomposable multifusion categories and a
  nonzero semisimple bimodule category, its bimodule over the two centres is closed.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

noncomputable section

universe w v

namespace TensorCat.FinBimodCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}
  (M : FinBimodCat k C D) [IsSemisimple M.carrier]

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

/-- The bimodule endofunctors with composition in the usual order form a multifusion
category. -/
theorem isMultifusion_endCat [IsSemisimple C.carrier] [IsSemisimple D.carrier] :
    IsMultifusion k M.endCat := by
  have := M.isMultifusion_oppositeEndCat
  have : (unmopFunctor M.oppositeEndCat).Additive := ⟨rfl⟩
  have : (unmopFunctor M.oppositeEndCat).Linear k := ⟨fun _ _ => rfl⟩
  exact IsMultifusion.mop k (C := M.oppositeEndCat)

/-- The centre of the endofunctors with composition in the usual order is the completion by
direct sums of the pairs of central objects. -/
theorem isDeligneProduct_endCentreFunctor [IsMultifusion k C.carrier] [IsMultifusion k D.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    IsDeligneProduct k M.endCentreFunctor :=
  haveI : M.toEndCentre.IsEquivalence :=
    (DrinfeldCenter.mopEquivalence M.oppositeEndCat.carrier).isEquivalence_functor
  (M.isDeligneProduct_oppositeEndCentreFunctor hC hD hM).comp_isEquivalence M.toEndCentre

/-- **The bimodule of bimodule endofunctors is closed.** -/
theorem isClosed_endBimodule [IsMultifusion k C.carrier] [IsMultifusion k D.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    M.endBimodule.IsClosed :=
  haveI := isFusion_center_of_isIndecomposable k hC
  haveI := isFusion_center_of_isIndecomposable k hD
  haveI : IsFusion k (DrinfeldCenter M.endCat) :=
    (M.isDeligneProduct_endCentreFunctor hC hD hM).isFusion
  (M.isDeligneProduct_endCentreFunctor hC hD hM).isDeligneTensorProduct

end TensorCat.FinBimodCat
