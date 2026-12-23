import Canon.Lemmas.TensorCat.CoendHopfPairing
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.TensorCat.DualCoendAntipode

/-!
# The antipode of the coend and the link of two evaluations

The antipode of the coend `∫ X ⊗ X∨` turns the link of two evaluations, which describes the pairing
of the coend, into the link with the inverse crossings, whichever of the two it is applied to.

* `TensorCat.dualCoendAntipodeTangle_whiskerRight_comp_tangle`,
  `TensorCat.whiskerLeft_dualCoendAntipodeTangle_comp_tangle`: the link with the antipode on the
  first or on the second pair of strands.
* `TensorCat.dualCoendAntipodeTangle_comp_whiskerRight_evaluation`: the antipode before an
  evaluation.
* `TensorCat.dualCoendAntipodeTangle_whiskerRight_comp_tangle_eq_monodromyAction`,
  `TensorCat.whiskerLeft_dualCoendAntipodeTangle_comp_tangle_eq_monodromyRightAction`: the same
  links by the actions of the double braiding.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An evaluation absorbs the double braiding of its source with another object. -/
theorem doubleBraiding_comp_whiskerRight_evaluation {T Y : C} (g : T ⟶ 𝟙_ C) :
    ((β_ T Y).hom ≫ (β_ Y T).hom) ≫ g ▷ Y = g ▷ Y := by
  rw [← whiskerRight_comp_doubleBraiding, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- An evaluation absorbs the double braiding of another object with its source. -/
theorem doubleBraiding_comp_whiskerLeft_evaluation {T V : C} (g : T ⟶ 𝟙_ C) :
    ((β_ V T).hom ≫ (β_ T V).hom) ≫ V ◁ g = V ◁ g := by
  rw [← whiskerLeft_comp_doubleBraiding, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- A crossing turned round an evaluation undoes a double braiding on its first strand. -/
theorem whiskerLeft_doubleBraiding_comp_crossed_evaluation {X V Y : C} (e : X ⊗ V ⟶ 𝟙_ C) :
    X ◁ ((β_ V Y).hom ≫ (β_ Y V).hom) ⊗≫ (β_ X V).hom ▷ Y ⊗≫
        V ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ⊗≫ ((β_ X V).inv ≫ e) ▷ Y =
      𝟙 _ ⊗≫ e ▷ Y := by
  calc _ = 𝟙 _ ⊗≫ (X ◁ ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ (β_ X (V ⊗ Y)).hom) ⊗≫
        V ◁ (β_ Y X).hom ⊗≫ ((β_ X V).inv ≫ e) ▷ Y := by
        rw [braiding_tensor_right_hom X V Y]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ X V).hom ▷ Y ⊗≫ (((β_ (V ⊗ X) Y).hom ≫ (β_ Y (V ⊗ X)).hom) ≫
          ((β_ X V).inv ≫ e) ▷ Y) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_right, braiding_tensor_right_hom X V Y,
          doubleBraiding_tensor_left]
        monoidal
    _ = _ := by
        rw [doubleBraiding_comp_whiskerRight_evaluation]
        calc _ = 𝟙 _ ⊗≫ ((β_ X V).hom ≫ (β_ X V).inv ≫ e) ▷ Y := by monoidal
          _ = _ := by rw [Iso.hom_inv_id_assoc]

/-- A crossing turned round an evaluation undoes a double braiding on its second strand. -/
theorem doubleBraiding_whiskerRight_comp_crossed_evaluation {V Y W : C} (e : Y ⊗ W ⟶ 𝟙_ C) :
    ((β_ V Y).hom ≫ (β_ Y V).hom) ▷ W ⊗≫ V ◁ (β_ Y W).hom ⊗≫
        ((β_ V W).hom ≫ (β_ W V).hom) ▷ Y ⊗≫ V ◁ ((β_ Y W).inv ≫ e) =
      𝟙 _ ⊗≫ V ◁ e := by
  have h : V ◁ (β_ Y W).hom ⊗≫ (β_ V W).hom ▷ Y ⊗≫ 𝟙 (W ⊗ (V ⊗ Y)) =
      (α_ V Y W).inv ≫ (β_ (V ⊗ Y) W).hom := by
    rw [braiding_tensor_left_hom]; monoidal
  calc _ = 𝟙 _ ⊗≫ ((β_ V Y).hom ≫ (β_ Y V).hom) ▷ W ⊗≫
        (V ◁ (β_ Y W).hom ⊗≫ (β_ V W).hom ▷ Y ⊗≫ 𝟙 (W ⊗ (V ⊗ Y))) ⊗≫
        (β_ W V).hom ▷ Y ⊗≫ V ◁ ((β_ Y W).inv ≫ e) := by monoidal
    _ = 𝟙 _ ⊗≫ (((β_ V Y).hom ≫ (β_ Y V).hom) ▷ W ≫ (β_ (V ⊗ Y) W).hom) ⊗≫
        (β_ W V).hom ▷ Y ⊗≫ V ◁ ((β_ Y W).inv ≫ e) := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (β_ Y W).hom ⊗≫ (((β_ V (W ⊗ Y)).hom ≫ (β_ (W ⊗ Y) V).hom) ≫
          V ◁ ((β_ Y W).inv ≫ e)) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_left, braiding_tensor_left_hom V Y W,
          braiding_tensor_right_hom V W Y, braiding_tensor_left_hom W Y V]
        monoidal
    _ = _ := by
        rw [doubleBraiding_comp_whiskerLeft_evaluation]
        calc _ = 𝟙 _ ⊗≫ V ◁ ((β_ Y W).hom ≫ (β_ Y W).inv ≫ e) := by monoidal
          _ = _ := by rw [Iso.hom_inv_id_assoc]

variable [LeftRigidCategory C]

/-- The pairing tangle with the antipode on the first pair of strands. -/
theorem dualCoendAntipodeTangle_whiskerRight_comp_tangle (X Y : C) :
    dualCoendAntipodeTangle X ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle (ᘁX : C) Y =
      𝟙 _ ⊗≫ X ◁ ((β_ Y (ᘁX : C)).inv ≫ (β_ (ᘁX : C) Y).inv) ▷ (ᘁY : C) ⊗≫
        (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
  set u := leftDualLoop X (β_ X (ᘁX : C)).inv
  have hu : (ᘁX : C) ◁ u ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) = (β_ X (ᘁX : C)).inv ≫ ε_ (ᘁX : C) X :=
    whiskerLeft_leftDualLoop_comp_evaluation X _
  calc _ = 𝟙 _ ⊗≫ (β_ X (ᘁX : C)).hom ▷ Y ▷ (ᘁY : C) ⊗≫
        (ᘁX : C) ◁ (u ▷ Y ≫ (β_ (ᘁ(ᘁX : C) : C) Y).hom ≫ (β_ Y (ᘁ(ᘁX : C) : C)).hom) ▷ (ᘁY : C) ⊗≫
        (ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
        simp only [coendPairingTangle, dualCoendAntipodeTangle, u,
          MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X (ᘁX : C)).hom ▷ Y ▷ (ᘁY : C) ⊗≫
        (ᘁX : C) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ (ᘁY : C) ⊗≫
        ((ᘁX : C) ◁ u ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) ▷ Y ▷ (ᘁY : C) ⊗≫
        ε_ (ᘁY : C) Y ⊗≫ 𝟙 _ := by
        rw [whiskerRight_comp_doubleBraiding]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((β_ Y (ᘁX : C)).inv ≫ (β_ (ᘁX : C) Y).inv) ≫
          (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C) ⊗≫
        (β_ X (ᘁX : C)).hom ▷ Y ▷ (ᘁY : C) ⊗≫
        (ᘁX : C) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ (ᘁY : C) ⊗≫
        ((ᘁX : C) ◁ u ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) ▷ Y ▷ (ᘁY : C) ⊗≫
        ε_ (ᘁY : C) Y ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y (ᘁX : C)).inv ≫ (β_ (ᘁX : C) Y).inv) ▷ (ᘁY : C) ⊗≫
        (X ◁ ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ⊗≫ (β_ X (ᘁX : C)).hom ▷ Y ⊗≫
          (ᘁX : C) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ⊗≫
          ((β_ X (ᘁX : C)).inv ≫ ε_ (ᘁX : C) X) ▷ Y) ▷ (ᘁY : C) ⊗≫
        ε_ (ᘁY : C) Y ⊗≫ 𝟙 _ := by
        rw [hu]; monoidal
    _ = _ := by
        rw [whiskerLeft_doubleBraiding_comp_crossed_evaluation]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

/-- The pairing tangle with the antipode on the second pair of strands. -/
theorem whiskerLeft_dualCoendAntipodeTangle_comp_tangle (X Y : C) :
    (X ⊗ (ᘁX : C)) ◁ dualCoendAntipodeTangle Y ≫ coendPairingTangle X (ᘁY : C) =
      𝟙 _ ⊗≫ X ◁ ((β_ Y (ᘁX : C)).inv ≫ (β_ (ᘁX : C) Y).inv) ▷ (ᘁY : C) ⊗≫
        (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
  set u := leftDualLoop Y (β_ Y (ᘁY : C)).inv
  have hu : (ᘁY : C) ◁ u ≫ ε_ (ᘁ(ᘁY : C) : C) (ᘁY : C) = (β_ Y (ᘁY : C)).inv ≫ ε_ (ᘁY : C) Y :=
    whiskerLeft_leftDualLoop_comp_evaluation Y _
  calc _ = 𝟙 _ ⊗≫ X ◁ (ᘁX : C) ◁ (β_ Y (ᘁY : C)).hom ⊗≫
        X ◁ (((ᘁX : C) ⊗ (ᘁY : C)) ◁ u ≫
          ((β_ (ᘁX : C) (ᘁY : C)).hom ≫ (β_ (ᘁY : C) (ᘁX : C)).hom) ▷ (ᘁ(ᘁY : C) : C)) ⊗≫
        (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁ(ᘁY : C) : C) (ᘁY : C)) ≫ (λ_ _).hom := by
        simp only [coendPairingTangle, dualCoendAntipodeTangle, u,
          MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ᘁX : C) ◁ (β_ Y (ᘁY : C)).hom ⊗≫
        X ◁ (((β_ (ᘁX : C) (ᘁY : C)).hom ≫ (β_ (ᘁY : C) (ᘁX : C)).hom) ▷ Y) ⊗≫
        X ◁ (ᘁX : C) ◁ ((ᘁY : C) ◁ u ≫ ε_ (ᘁ(ᘁY : C) : C) (ᘁY : C)) ⊗≫
        ε_ (ᘁX : C) X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [MonoidalCategory.tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((((β_ Y (ᘁX : C)).inv ≫ (β_ (ᘁX : C) Y).inv) ≫
          (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C)) ⊗≫
        X ◁ (ᘁX : C) ◁ (β_ Y (ᘁY : C)).hom ⊗≫
        X ◁ (((β_ (ᘁX : C) (ᘁY : C)).hom ≫ (β_ (ᘁY : C) (ᘁX : C)).hom) ▷ Y) ⊗≫
        X ◁ (ᘁX : C) ◁ ((ᘁY : C) ◁ u ≫ ε_ (ᘁ(ᘁY : C) : C) (ᘁY : C)) ⊗≫
        ε_ (ᘁX : C) X ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y (ᘁX : C)).inv ≫ (β_ (ᘁX : C) Y).inv) ▷ (ᘁY : C) ⊗≫
        X ◁ (((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C) ⊗≫
          (ᘁX : C) ◁ (β_ Y (ᘁY : C)).hom ⊗≫
          ((β_ (ᘁX : C) (ᘁY : C)).hom ≫ (β_ (ᘁY : C) (ᘁX : C)).hom) ▷ Y ⊗≫
          (ᘁX : C) ◁ ((β_ Y (ᘁY : C)).inv ≫ ε_ (ᘁY : C) Y)) ⊗≫
        ε_ (ᘁX : C) X ⊗≫ 𝟙 _ := by
        rw [hu]; monoidal
    _ = _ := by
        rw [doubleBraiding_whiskerRight_comp_crossed_evaluation]
        simp only [MonoidalCategory.tensorHom_def']
        monoidal

/-- The antipode followed by `ev ∘ (g ⊗ X∨∨)` is `ev ∘ (X ⊗ g)`. -/
theorem dualCoendAntipodeTangle_comp_whiskerRight_evaluation {X : C}
    (g : (ᘁX : C) ⟶ (ᘁX : C)) :
    dualCoendAntipodeTangle X ≫ g ▷ (ᘁ(ᘁX : C) : C) ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
      X ◁ g ≫ ε_ (ᘁX : C) X := by
  rw [dualCoendAntipodeTangle, Category.assoc, whisker_exchange_assoc,
    whiskerLeft_leftDualLoop_comp_evaluation, ← braiding_naturality_right_assoc,
    Iso.hom_inv_id_assoc]

/-- The action by the double braiding is natural. -/
theorem whiskerLeft_comp_monodromyAction (M : C) {Y Y' : C} (f : Y ⟶ Y') :
    (M ⊗ (ᘁM : C)) ◁ f ≫ monodromyAction M Y' = monodromyAction M Y ≫ f := by
  rw [monodromyAction, monodromyAction, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_comp_doubleBraiding,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]
  simp

/-- With the antipode on its first pair of strands, `X` and `X∨`, the link is the action on `X∨`,
after `X∨` has crossed `M ⊗ M∨`. -/
theorem dualCoendAntipodeTangle_whiskerRight_comp_tangle_eq_monodromyAction (X M : C) :
    dualCoendAntipodeTangle X ▷ (M ⊗ (ᘁM : C)) ≫ coendPairingTangle (ᘁX : C) M =
      (α_ _ _ _).hom ≫ X ◁ ((β_ (M ⊗ (ᘁM : C)) (ᘁX : C)).inv ≫ monodromyAction M (ᘁX : C)) ≫
        ε_ (ᘁX : C) X := by
  have h : (β_ (M ⊗ (ᘁM : C)) (ᘁX : C)).inv ≫ monodromyAction M (ᘁX : C) =
      (α_ _ _ _).inv ≫ ((β_ M (ᘁX : C)).inv ≫ (β_ (ᘁX : C) M).inv) ▷ (ᘁM : C) ≫
        (α_ _ _ _).hom ≫ (ᘁX : C) ◁ ε_ (ᘁM : C) M ≫ (ρ_ (ᘁX : C)).hom := by
    have e := whiskerLeft_braiding_comp_evaluation X M
    rw [monodromyAction, braiding_tensor_left_inv, MonoidalCategory.whiskerLeft_comp_assoc]
    simp [reassoc_of% e]
  rw [dualCoendAntipodeTangle_whiskerRight_comp_tangle, h, MonoidalCategory.tensorHom_def']
  monoidal

/-- With the antipode on its second pair of strands, `V` and `V∨`, the link is the action from the
right on `V`, after `V` has crossed `M ⊗ M∨`. -/
theorem whiskerLeft_dualCoendAntipodeTangle_comp_tangle_eq_monodromyRightAction (M V : C) :
    (M ⊗ (ᘁM : C)) ◁ dualCoendAntipodeTangle V ≫ coendPairingTangle M (ᘁV : C) =
      (α_ _ _ _).inv ≫ ((β_ V (M ⊗ (ᘁM : C))).inv ≫ monodromyRightAction V M) ▷ (ᘁV : C) ≫
        ε_ (ᘁV : C) V := by
  have h : (β_ V (M ⊗ (ᘁM : C))).inv ≫ monodromyRightAction V M =
      (α_ _ _ _).hom ≫ M ◁ ((β_ V (ᘁM : C)).inv ≫ (β_ (ᘁM : C) V).inv) ≫ (α_ _ _ _).inv ≫
        ε_ (ᘁM : C) M ▷ V ≫ (λ_ V).hom := by
    have e := braiding_whiskerRight_comp_evaluation M V
    rw [monodromyRightAction, braiding_tensor_right_inv, comp_whiskerRight_assoc]
    simp [reassoc_of% e]
  rw [whiskerLeft_dualCoendAntipodeTangle_comp_tangle, h, MonoidalCategory.tensorHom_def]
  monoidal

end TensorCat
