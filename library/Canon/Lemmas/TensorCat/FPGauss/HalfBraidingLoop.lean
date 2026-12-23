/-
The closed kink of an object of the Drinfeld centre, computed in the underlying category.
-/
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.TensorCat.CenterOfBraided

/-!
# The loop of a half-braiding

Let `b` be a half-braiding of an object `T` of a monoidal category and `T'` a right dual of
`T`. The loop of `b` is the endomorphism `𝟙 ⟶ T ⊗ T' ⟶ T' ⊗ T ⟶ 𝟙` of the unit object made
of the coevaluation, the half-braiding of `T` at `T'` and the evaluation.

* `TensorCat.coevaluation_halfBraiding_evaluation_eq`: the loop does not depend on the right
  dual.
* `TensorCat.rightTrace_leftPartialTrace_halfBraiding_inv`: for a two-sided dual `T'`, the loop
  is the closure on both strands of the inverse of the half-braiding of `T` at `T` itself: the
  left strand is closed to the left and the right strand to the right.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The loop `𝟙 ⟶ T ⊗ T' ⟶ T' ⊗ T ⟶ 𝟙` of a half-braiding of `T` does not depend on the
right dual `T'` of `T`. -/
theorem coevaluation_halfBraiding_evaluation_eq {T : C} (b : HalfBraiding T) (T' T'' : C)
    [ExactPairing T T'] [ExactPairing T T''] :
    η_ T T' ≫ (b.β T').hom ≫ ε_ T T' = η_ T T'' ≫ (b.β T'').hom ≫ ε_ T T'' := by
  have h1 := Pivotal.coevaluation_rightMate T T' T T'' (𝟙 T)
  have h2 := Pivotal.rightMate_evaluation T T' T T'' (𝟙 T)
  rw [id_whiskerRight, Category.comp_id] at h1
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h2
  rw [← h1, ← h2, Category.assoc, b.naturality_assoc]

/-- Capping the two right strands after the inverse half-braiding of `T` at `T` is capping the
two left strands after the half-braiding of `T` at its left dual `T'`: naturality of the
half-braiding at the evaluation `T ⊗ T' ⟶ 𝟙`. -/
theorem halfBraiding_inv_whiskerRight_comp_evaluation {T : C} (b : HalfBraiding T) (T' : C)
    [ExactPairing T' T] :
    (b.β T).inv ▷ T' ≫ (α_ T T T').hom ≫ T ◁ ε_ T' T ≫ (ρ_ T).hom =
      (α_ T T T').hom ≫ T ◁ (b.β T').hom ≫ (α_ T T' T).inv ≫ ε_ T' T ▷ T ≫ (λ_ T).hom := by
  have h := b.naturality (ε_ T' T)
  rw [b.monoidal, halfBraiding_unit_hom] at h
  have h' := congrArg (fun f => (b.β T).inv ▷ T' ≫ (α_ T T T').hom ≫ f ≫ (λ_ T).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc] at h'
  exact h'

/-- **The loop of a half-braiding as a doubly closed kink.** For a two-sided dual `T'` of `T`,
closing the left strand of the inverse of the half-braiding `T ⊗ T ⟶ T ⊗ T` to the left and
the remaining strand to the right gives the loop `𝟙 ⟶ T ⊗ T' ⟶ T' ⊗ T ⟶ 𝟙` through the
half-braiding of `T` at `T'`. -/
theorem rightTrace_leftPartialTrace_halfBraiding_inv {T : C} (b : HalfBraiding T) (T' : C)
    [ExactPairing T T'] [ExactPairing T' T] :
    Pivotal.rightTrace T T' (Pivotal.leftPartialTrace T T' (b.β T).inv) =
      η_ T T' ≫ (b.β T').hom ≫ ε_ T T' := by
  dsimp only [Pivotal.rightTrace, Pivotal.leftPartialTrace]
  calc
    _ = η_ T T' ⊗≫ η_ T' T ▷ (T ⊗ T') ⊗≫ T' ◁ (b.β T).inv ▷ T' ⊗≫
          (ε_ T T' ▷ (T ⊗ T') ≫ 𝟙_ C ◁ ε_ T' T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ T T' ⊗≫ η_ T' T ▷ (T ⊗ T') ⊗≫ T' ◁ (b.β T).inv ▷ T' ⊗≫
          ((T' ⊗ T) ◁ ε_ T' T ≫ ε_ T T' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = η_ T T' ⊗≫ η_ T' T ▷ (T ⊗ T') ⊗≫
          T' ◁ ((b.β T).inv ▷ T' ≫ (α_ T T T').hom ≫ T ◁ ε_ T' T ≫ (ρ_ T).hom) ⊗≫
            ε_ T T' := by
      monoidal
    _ = η_ T T' ⊗≫ (η_ T' T ▷ (T ⊗ T') ≫ (T' ⊗ T) ◁ (b.β T').hom) ⊗≫
          T' ◁ ε_ T' T ▷ T ⊗≫ ε_ T T' := by
      rw [halfBraiding_inv_whiskerRight_comp_evaluation]
      monoidal
    _ = η_ T T' ⊗≫ (𝟙_ C ◁ (b.β T').hom ≫ η_ T' T ▷ (T' ⊗ T)) ⊗≫
          T' ◁ ε_ T' T ▷ T ⊗≫ ε_ T T' := by
      rw [whisker_exchange]
    _ = η_ T T' ≫ (b.β T').hom ⊗≫ (η_ T' T ▷ T' ⊗≫ T' ◁ ε_ T' T) ▷ T ⊗≫ ε_ T T' := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

end TensorCat
