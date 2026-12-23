import Canon.Other.Proofs.Lemmas.Category.Center.MopEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.EvaluationCentre
import Mathlib.CategoryTheory.Retract

/-!
# The evaluation seen in the centre of the opposite

Followed by the functor to the centre of the monoidal opposite, the evaluation of a non-degenerate
braided fusion category is still bijective on morphisms of compact objects, and every object with
a compact carrier is a direct summand of a value at a compact object.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon.BraidedTensorCatProduct

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
  (hA : A.IsBraidedFusion) (hN : A.IsNondegenerate) {H : P.carrier ⥤ DrinfeldCenter A.carrier}
  (θ : π.box ⋙ H ≅ (CentralAlgebra.id A).pairFunctor)
  (hH : IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget A.carrier))

attribute [local instance] Cardinal.fact_isRegular_aleph0

include π θ hA hH hN

/-- The evaluation, followed by the functor to the centre of the opposite, is bijective on
morphisms of compact objects. -/
theorem bijective_map_mopFunctor (p q : P.carrier) [IsFinitelyPresentable.{w} p]
    [IsFinitelyPresentable.{w} q] :
    Function.Bijective fun f : p ⟶ q ↦ (H ⋙ DrinfeldCenter.mopFunctor).map f :=
  (DrinfeldCenter.bijective_mopFunctor_map (H.obj p) (H.obj q)).comp
    (π.bijective_map hA θ hH hN p q)

/-- Each object of the centre of the opposite with a compact carrier is a direct summand of a
value of the evaluation followed by the functor to that centre. -/
theorem exists_retract_map_mopFunctor (Z : DrinfeldCenter A.carrierᴹᵒᵖ)
    [IsFinitelyPresentable.{w} Z.1] :
    ∃ p : P.carrier, IsFinitelyPresentable.{w} p ∧
      Nonempty (Retract Z ((H ⋙ DrinfeldCenter.mopFunctor).obj p)) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := DrinfeldCenter.exists_mopFunctor_obj_iso Z
  have : IsFinitelyPresentable.{w} W.1 := by
    rw [hW]
    exact isCardinalPresentable_of_equivalence Z.1 _ (mopEquiv A.carrier).symm
  obtain ⟨p, hp, ⟨r⟩⟩ := π.exists_retract_map hA θ hH hN W
  exact ⟨p, hp, ⟨(Retract.ofIso e.symm).trans (r.map DrinfeldCenter.mopFunctor)⟩⟩

end Canon.BraidedTensorCatProduct
