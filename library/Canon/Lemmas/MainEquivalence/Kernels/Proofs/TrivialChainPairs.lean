import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TurnPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedSection

/-!
# Chains one of whose two steps is trivial

Every chain by which a colour acts is a step of one by which two colours act and whose other step is
a trivial modification.

## Main results

* `SatakeTheory.MainEquivalence.exists_pairsWithTrivialLater`: the second step is trivial.
* `SatakeTheory.MainEquivalence.exists_pairsWithTrivialFirst`: the first step is trivial.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
  SatakeTheory.CoarseFunctor DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {n r t s : ℕ}
  (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q) (e : Fin (t + 1) → Fin s)

/-- **Chains with a trivial second step** over every chain by which the first colour acts. -/
theorem exists_pairsWithTrivialLater :
    ∃ (T : (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).toBasedCategory ⥤ᵇ
        (pairFibre L q hq e).toBasedCategory)
      (W : (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).toBasedCategory ⥤ᵇ
        (droppedPairs L r (e ∘ q ∘ rightLabel n r)).toBasedCategory),
      Nonempty (T.comp (firstOfPair L q hq e) ⟶ BasedFunctor.id _) ∧
        Nonempty (T.comp (laterOfPair L q hq e) ⟶ W.comp (colouredSection L r _)) := by
  obtain ⟨θ, hθ⟩ := exists_pairsOfPair L q hq e
  obtain ⟨W, ⟨α⟩⟩ := (isPointEquivalence_pairEnds L r (e ∘ q ∘ rightLabel n r)).exists_lift
    (labelsLast L (e ∘ q ∘ leftLabel n r))
  obtain ⟨β⟩ := nonempty_colouredSection_ends L r (e ∘ q ∘ rightLabel n r) (D := GlobalCut.start _)
    ((start_eq_lift (toColourAction r _) fun _ => rfl).symm.trans
      (start_eq_lift (toHeckeMap r _) fun _ => rfl))
  let γ : (BasedFunctor.id _).comp (labelsLast L (e ∘ q ∘ leftLabel n r)) ⟶
      (W.comp (colouredSection L r (e ∘ q ∘ rightLabel n r))).comp (labelsFirst L _) :=
    invTransformation (BasedCategory.whiskerLeft W β ≫ α)
  obtain ⟨T, ⟨δ⟩⟩ := hθ.exists_lift (pairLift (BasedFunctor.id _)
    (W.comp (colouredSection L r (e ∘ q ∘ rightLabel n r))) γ)
  exact ⟨T, W, ⟨BasedCategory.whiskerRight δ (fiberProductFst _ _)⟩,
    ⟨BasedCategory.whiskerRight δ (fiberProductSnd _ _)⟩⟩

/-- **Chains with a trivial first step** over every chain by which the second colour acts. -/
theorem exists_pairsWithTrivialFirst :
    ∃ (T : (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).toBasedCategory ⥤ᵇ
        (pairFibre L q hq e).toBasedCategory)
      (W : (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).toBasedCategory ⥤ᵇ
        (droppedPairs L n (e ∘ q ∘ leftLabel n r)).toBasedCategory),
      Nonempty (T.comp (laterOfPair L q hq e) ⟶ BasedFunctor.id _) ∧
        Nonempty (T.comp (firstOfPair L q hq e) ⟶ W.comp (colouredSection L n _)) := by
  obtain ⟨θ, hθ⟩ := exists_pairsOfPair L q hq e
  obtain ⟨W, ⟨α⟩⟩ := (isPointEquivalence_pairEnds L n (e ∘ q ∘ leftLabel n r)).exists_lift
    (labelsFirst L (e ∘ q ∘ rightLabel n r))
  obtain ⟨β⟩ := nonempty_colouredSection_ends L n (e ∘ q ∘ leftLabel n r) (D := finish _)
    ((finish_eq_lift (toColourAction n _) fun _ => rfl).symm.trans
      (finish_eq_lift (toHeckeMap n _) fun _ => rfl))
  let γ : (W.comp (colouredSection L n (e ∘ q ∘ leftLabel n r))).comp (labelsLast L _) ⟶
      (BasedFunctor.id _).comp (labelsFirst L (e ∘ q ∘ rightLabel n r)) :=
    BasedCategory.whiskerLeft W β ≫ α
  obtain ⟨T, ⟨δ⟩⟩ := hθ.exists_lift (pairLift
    (W.comp (colouredSection L n (e ∘ q ∘ leftLabel n r))) (BasedFunctor.id _) γ)
  exact ⟨T, W, ⟨BasedCategory.whiskerRight δ (fiberProductSnd _ _)⟩,
    ⟨BasedCategory.whiskerRight δ (fiberProductFst _ _)⟩⟩

end SatakeTheory.MainEquivalence

end
