import Canon.Other.Proofs.Lemmas.Category.AdjunctionFrobenius

/-!
# States from endomorphisms of a right adjoint

For an adjunction `l ⊣ r` a 2-cell `c : r ⟶ r` gives the state `η ≫ l ◁ c` of the monoid `l ≫ r`.
Composition of 2-cells becomes the product of states, and `c` is determined by its state.

## Main results

* `Bicategory.Adjunction.state_mul`: the product of two states is the state of the composite.
* `Bicategory.Adjunction.eq_id_of_state_eq_unit`: only the identity has the unit as its state.
-/

namespace CategoryTheory.Bicategory.Adjunction


universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- The product of the states of two 2-cells is the state of their composite. -/
theorem state_mul (adj : l ⊣ r) (c c' : r ⟶ r) :
    (adj.unit ≫ l ◁ c) ≫ (Bicategory.rightUnitor (l ≫ r)).inv ≫
        (l ≫ r) ◁ (adj.unit ≫ l ◁ c') ≫
          (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)) =
      adj.unit ≫ l ◁ (c ≫ c') := by
  calc _ = adj.unit ≫ l ◁ c ≫ (𝟙 (l ≫ r) ⊗≫ (l ◁ (r ◁ adj.unit)) ⊗≫
        l ◁ ((r ≫ l) ◁ c' ≫ adj.counit ▷ r) ⊗≫ 𝟙 (l ≫ r)) := by
        bicategory
    _ = adj.unit ≫ l ◁ c ≫ (𝟙 (l ≫ r) ⊗≫ l ◁ rightZigzag adj.unit adj.counit ⊗≫
        l ◁ c' ⊗≫ 𝟙 (l ≫ r)) := by
        rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

/-- A 2-cell with the unit as its state is the identity. -/
theorem eq_id_of_state_eq_unit (adj : l ⊣ r) {c : r ⟶ r}
    (h : adj.unit ≫ l ◁ c = adj.unit) : c = 𝟙 r := by
  calc c = 𝟙 r ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ c ⊗≫ 𝟙 r := by
        rw [adj.right_triangle]; bicategory
    _ = 𝟙 r ⊗≫ r ◁ adj.unit ⊗≫ (adj.counit ▷ r ≫ 𝟙 b ◁ c) ⊗≫ 𝟙 r := by
        dsimp [rightZigzag]; bicategory
    _ = 𝟙 r ⊗≫ r ◁ (adj.unit ≫ l ◁ c) ⊗≫ adj.counit ▷ r ⊗≫ 𝟙 r := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 r ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 r := by
        rw [h]; dsimp [rightZigzag]; bicategory
    _ = 𝟙 r := by rw [adj.right_triangle]; bicategory

end CategoryTheory.Bicategory.Adjunction
