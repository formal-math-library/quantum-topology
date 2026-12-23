/-
The partial traces of a ribbon category through the trace calculus for two-sided duals.
-/
import Canon.ModifiedTrace
import Canon.Lemmas.ModifiedTrace.TwistedDuality

/-!
# Partial traces of a ribbon category and two-sided duals

The twist `θ` of a ribbon category makes the right dual `Xᘁ` a two-sided dual of `X`, through
the pairing `TensorCat.twistedPairing θ X`. The partial traces of `Canon.ModifiedTrace` are the
partial traces of the trace calculus `Canon.Lemmas.Pivotal.Trace` for this pairing:

* `ModifiedTrace.rightPartialTrace_eq` holds by definition;
* `ModifiedTrace.leftPartialTrace_eq` needs the ribbon axiom, through
  `ModifiedTrace.twistedCoevaluation_eq_coevaluation`.

Moreover `ModifiedTrace.rightPartialTrace_braiding`: the right partial trace of the braiding of
`J` with itself is the twist of `J`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The evaluation on the other side is the evaluation of the pairing twisted by `θ`. -/
theorem twistedEvaluation_eq_evaluation (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    twistedEvaluation θ X =
      @ExactPairing.evaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X) := rfl

/-- The right partial trace is the right partial trace of the trace calculus for two-sided
duals, for the pairing twisted by `θ`. -/
theorem rightPartialTrace_eq (θ : 𝟭 C ≅ 𝟭 C) {V V' : C} (W : C) (f : V ⊗ W ⟶ V' ⊗ W) :
    rightPartialTrace θ W f =
      @Pivotal.rightPartialTrace C _ _ W Wᘁ _ (TensorCat.twistedPairing θ W) V V' f := rfl

/-- For a ribbon structure, the coevaluation on the other side is the coevaluation of the
pairing twisted by `θ`, which is built from the inverse braiding and the inverse twist. -/
theorem twistedCoevaluation_eq_coevaluation {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (X : C) :
    twistedCoevaluation θ X =
      @ExactPairing.coevaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X) :=
  coevaluation_comp_braiding_comp_twist hθ X

/-- For a ribbon structure, the left partial trace is the left partial trace of the trace
calculus for two-sided duals, for the pairing twisted by `θ`. -/
theorem leftPartialTrace_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (W : C) {V V' : C}
    (f : W ⊗ V ⟶ W ⊗ V') :
    leftPartialTrace θ W f =
      @Pivotal.leftPartialTrace C _ _ W Wᘁ _ (TensorCat.twistedPairing θ W) V V' f := by
  dsimp only [leftPartialTrace, Pivotal.leftPartialTrace]
  rw [twistedCoevaluation_eq_coevaluation hθ]

/-- The right partial trace of the braiding of `J` with itself is the twist of `J`. -/
theorem rightPartialTrace_braiding (θ : 𝟭 C ≅ 𝟭 C) (J : C) :
    rightPartialTrace θ J (β_ J J).hom = θ.hom.app J :=
  Pivotal.rightPartialTrace_braiding J Jᘁ (θ.app J)

end ModifiedTrace
