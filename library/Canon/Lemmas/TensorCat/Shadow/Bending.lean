/-
A vector joined along a turned leg.
-/
import Canon.Lemmas.TensorCat.Shadow.Contraction

/-!
# Joining along turned legs

Bending a leg of a turned vector by the turned cap is bending the leg of the vector by the cap.
So two vectors joined along a turned leg are, turned, the two joined along an inner leg.

## Main results

* `TensorCat.Shadow.bend_turn`, `TensorCat.Shadow.turn_mergeEdge_turn`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A leg bent by the turned cap after turning the vector is the leg bent by the cap. -/
theorem bend_turn (hθ : IsTwist θ) {M M' W : C} {c : M ⊗ M' ⟶ 𝟙_ C} (hc : IsBalancedCap θ c)
    (f : 𝟙_ C ⟶ M' ⊗ W) :
    𝟙 M ⊗≫ turn θ f ▷ M ⊗≫ W ◁ turnCap θ c ⊗≫ 𝟙 W =
      𝟙 M ⊗≫ M ◁ f ⊗≫ c ▷ W ⊗≫ 𝟙 W := by
  obtain ⟨t, ht⟩ : ∃ t : M' ⟶ M', θ.hom.app M' = t := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : M ⟶ M, θ.hom.app M = s := ⟨_, rfl⟩
  have hcc : M ◁ (t ≫ t) ≫ (β_ M M').hom ≫ (β_ M' M).hom ≫ c = c := by
    have h : θ.hom.app (M ⊗ M') ≫ c = c := by
      simpa [hθ.app_unit] using (θ.hom.naturality c).symm
    have hm' : M ◁ t ≫ (β_ M M').hom ≫ (β_ M' M).hom =
        (β_ M M').hom ≫ (β_ M' M).hom ≫ M ◁ t := by
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_left]
    have hc' : s ▷ M' ≫ c = M ◁ t ≫ c := by
      rw [← hs, ← ht]; exact hc
    refine Eq.trans ?_ h
    rw [hθ M M', hs, ht, tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    dsimp only [Functor.id_obj]
    rw [hc', ← reassoc_of% hm', ← reassoc_of% hm']
  simp only [turn, turnCap, ht]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ M ⊗≫ t ▷ (W ⊗ M) ⊗≫
          ((β_ M' W).hom ≫ W ◁ t) ▷ M ⊗≫ W ◁ ((β_ M' M).hom ≫ c) ⊗≫ 𝟙 W := by
      monoidal
    _ = 𝟙 _ ⊗≫ f ▷ M ⊗≫ ((t ≫ t) ▷ (W ⊗ M) ≫ (β_ M' (W ⊗ M)).hom) ⊗≫
          W ◁ c ⊗≫ 𝟙 W := by
      rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = 𝟙 M ⊗≫ M ◁ f ⊗≫ (β_ M (M' ⊗ W)).hom ⊗≫
          ((t ≫ t) ▷ (W ⊗ M) ≫ (β_ M' (W ⊗ M)).hom) ⊗≫
          W ◁ c ⊗≫ 𝟙 W := by
      have e : 𝟙 M ⊗≫ f ▷ M = 𝟙 M ⊗≫ M ◁ f ≫ (β_ M (M' ⊗ W)).hom := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal
      calc
        _ = (𝟙 M ⊗≫ f ▷ M) ⊗≫
              ((t ≫ t) ▷ (W ⊗ M) ≫ (β_ M' (W ⊗ M)).hom) ⊗≫
              W ◁ c ⊗≫ 𝟙 W := by monoidal
        _ = _ := by
          rw [e]; monoidal
    _ = 𝟙 M ⊗≫ M ◁ f ⊗≫ ((β_ M M').hom ≫ (t ≫ t) ▷ M) ▷ W ⊗≫
          (M' ◁ (β_ M W).hom ≫ (β_ M' (W ⊗ M)).hom) ⊗≫ W ◁ c ⊗≫ 𝟙 W := by
      rw [BraidedCategory.braiding_tensor_right_hom M M' W]
      calc
        _ = 𝟙 M ⊗≫ M ◁ f ⊗≫ (β_ M M').hom ▷ W ⊗≫ (M' ◁ (β_ M W).hom ≫
              (t ≫ t) ▷ (W ⊗ M)) ≫ (β_ M' (W ⊗ M)).hom ⊗≫
              W ◁ c ⊗≫ 𝟙 W := by monoidal
        _ = _ := by
          rw [whisker_exchange]; monoidal
    _ = 𝟙 M ⊗≫ M ◁ f ⊗≫
          ((β_ M M').hom ≫ (t ≫ t) ▷ M ≫ (β_ M' M).hom) ▷ W ⊗≫
          ((β_ (M ⊗ M') W).hom ≫ W ◁ c) ⊗≫ 𝟙 W := by
      rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 M ⊗≫ M ◁ f ⊗≫
          (M ◁ (t ≫ t) ≫ (β_ M M').hom ≫ (β_ M' M).hom ≫ c) ▷ W ⊗≫
          𝟙 W := by
      rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left,
        BraidedCategory.braiding_naturality_right_assoc]
      monoidal
    _ = _ := by rw [hcc]

/-- Two vectors joined along a turned leg are, turned, the two joined along an inner leg. -/
theorem turn_mergeEdge_turn (hθ : IsTwist θ) {A B M M' P Q : C} {c : M ⊗ M' ⟶ 𝟙_ C}
    (hc : IsBalancedCap θ c) (f : 𝟙_ C ⟶ A ⊗ (M ⊗ B)) (g : 𝟙_ C ⟶ M' ⊗ (P ⊗ Q)) :
    turn θ (mergeEdge (turnCap θ c) (turn θ g ⊗≫ 𝟙 (P ⊗ (Q ⊗ M')))
        (turn θ f ⊗≫ 𝟙 (M ⊗ (B ⊗ A))) ⊗≫ 𝟙 ((P ⊗ (Q ⊗ B)) ⊗ A)) ⊗≫
        𝟙 (A ⊗ (P ⊗ (Q ⊗ B))) =
      mergeInner c f g := by
  let u : M ⊗ B ⟶ P ⊗ (Q ⊗ B) :=
    (𝟙 M ⊗≫ M ◁ g ⊗≫ c ▷ (P ⊗ Q) ⊗≫ 𝟙 (P ⊗ Q)) ▷ B ⊗≫ 𝟙 (P ⊗ (Q ⊗ B))
  have e : mergeEdge (turnCap θ c) (turn θ g ⊗≫ 𝟙 (P ⊗ (Q ⊗ M')))
      (turn θ f ⊗≫ 𝟙 (M ⊗ (B ⊗ A))) ⊗≫ 𝟙 ((P ⊗ (Q ⊗ B)) ⊗ A) = turn θ f ≫ u ▷ A := by
    calc
      _ = 𝟙 _ ⊗≫ (turn θ g ▷ 𝟙_ C ≫ ((P ⊗ Q) ⊗ M') ◁ turn θ f) ⊗≫
            (P ⊗ Q) ◁ turnCap θ c ▷ (B ⊗ A) ⊗≫ 𝟙 ((P ⊗ (Q ⊗ B)) ⊗ A) := by
        simp only [mergeEdge, tensorHom_def]
        monoidal
      _ = turn θ f ⊗≫ (𝟙 M ⊗≫ turn θ g ▷ M ⊗≫ (P ⊗ Q) ◁ turnCap θ c ⊗≫ 𝟙 (P ⊗ Q)) ▷ B ▷ A ⊗≫
            𝟙 ((P ⊗ (Q ⊗ B)) ⊗ A) := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        refine (congrArg (fun t => turn θ f ⊗≫ t ▷ B ▷ A ⊗≫ 𝟙 ((P ⊗ (Q ⊗ B)) ⊗ A))
          (Eq.trans (by monoidal) (bend_turn hθ hc g))).trans ?_
        simp only [u]
        monoidal
  rw [e]
  have h := turn_comp (θ := θ) f u
  rw [← h, turn_turn hθ]
  simp only [mergeInner, u]
  monoidal

end TensorCat.Shadow
