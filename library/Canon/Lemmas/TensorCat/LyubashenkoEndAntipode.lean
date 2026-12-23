/-
The Hopf algebra laws of the antipode of the Lyubashenko end.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.LyubashenkoEndAction
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence

/-!
# The antipode of the end `∫_X X ⊗ X*`

The equation which defines the antipode of an end by twist, braiding and pivotal map says that it
acts on an object as the transpose of the action on its dual, and so it is inverse to the identity
for convolution.

## Main results

* `LyubashenkoEnd.antipode_evaluation`: the antipode as a transposed action.
* `LyubashenkoEnd.antipode_left`, `LyubashenkoEnd.antipode_right`: the laws of an antipode.
-/

universe v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory EndConstruction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- The antipode followed by the action is the transpose of the action on the dual. -/
theorem antipode_evaluation (Y : C) :
    (Yᘁ : C) ◁ (E.antipode ▷ Y ≫ E.action Y) ≫ ε_ Y (Yᘁ : C) =
      (α_ _ _ _).inv ≫ ((β_ E.obj (Yᘁ : C)).inv ≫ E.action (Yᘁ : C)) ▷ Y ≫ ε_ Y (Yᘁ : C) := by
  have hpiv : canonicalPivotal Y ▷ (Yᘁ : C) ≫
      ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) =
      (BalancedCategory.twist Y).hom ▷ (Yᘁ : C) ≫ (β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C) := by
    rw [canonicalPivotal_eq, comp_whiskerRight, Category.assoc,
      TensorCat.drinfeldMorphism_whiskerRight_comp_evaluation]
  have hslide : (β_ (Yᘁ : C) Y).inv ≫ (Yᘁ : C) ◁ (BalancedCategory.twist Y).hom =
      (BalancedCategory.twist Y).hom ▷ (Yᘁ : C) ≫ (β_ (Yᘁ : C) Y).inv :=
    (braiding_inv_naturality_left _ _).symm
  -- the action on the dual, read through the antipode
  have hact : E.action (Yᘁ : C) = (E.antipode ≫ E.π Y) ▷ (Yᘁ : C) ≫
      ((β_ (Yᘁ : C) Y).inv ▷ (Yᘁ : C) ⊗≫
        (Yᘁ : C) ◁ ((β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C)) ⊗≫ 𝟙 (Yᘁ : C)) := by
    calc E.action (Yᘁ : C) = E.π (Yᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (Yᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 (Yᘁ : C) := by
          simp only [action]; monoidal
      _ = (E.antipode ≫ E.π Y) ▷ (Yᘁ : C) ≫
            ((BalancedCategory.twist Y).inv ▷ (Yᘁ : C)) ▷ (Yᘁ : C) ≫
            (β_ (Yᘁ : C) Y).inv ▷ (Yᘁ : C) ⊗≫
            (Yᘁ : C) ◁ (canonicalPivotal Y ▷ (Yᘁ : C) ≫
              ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ 𝟙 (Yᘁ : C) := by
          rw [← E.antipode_π Y]; monoidal
      _ = (E.antipode ≫ E.π Y) ▷ (Yᘁ : C) ≫ ((BalancedCategory.twist Y).inv ▷ (Yᘁ : C) ≫
            (β_ (Yᘁ : C) Y).inv ≫ (Yᘁ : C) ◁ (BalancedCategory.twist Y).hom) ▷ (Yᘁ : C) ⊗≫
              (Yᘁ : C) ◁ ((β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C)) ⊗≫ 𝟙 (Yᘁ : C) := by
          rw [hpiv]; monoidal
      _ = _ := by
          rw [hslide, inv_hom_whiskerRight_assoc]
  rw [hact]
  have hg : (β_ E.obj (Yᘁ : C)).inv ≫ (E.antipode ≫ E.π Y) ▷ (Yᘁ : C) =
      (Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ≫ (β_ (Y ⊗ (Yᘁ : C)) (Yᘁ : C)).inv :=
    (braiding_inv_naturality_right _ _).symm
  calc (Yᘁ : C) ◁ (E.antipode ▷ Y ≫ E.action Y) ≫ ε_ Y (Yᘁ : C)
      = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ▷ Y ⊗≫
          (((Yᘁ : C) ⊗ Y) ◁ ε_ Y (Yᘁ : C) ≫ ε_ Y (Yᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [action]; monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ▷ Y ⊗≫
          (ε_ Y (Yᘁ : C) ▷ (Yᘁ : C) ≫ (β_ (Yᘁ : C) (𝟙_ C)).inv) ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [whisker_exchange, braiding_inv_tensorUnit_right]; monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ▷ Y ⊗≫
          ((β_ (Yᘁ : C) ((Yᘁ : C) ⊗ Y)).inv ≫ (Yᘁ : C) ◁ ε_ Y (Yᘁ : C)) ▷ Y ⊗≫
            ε_ Y (Yᘁ : C) := by
        rw [braiding_inv_naturality_left]
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ▷ Y ⊗≫
          ((Yᘁ : C) ◁ (β_ (Yᘁ : C) Y).inv ⊗≫ (β_ (Yᘁ : C) (Yᘁ : C)).inv ▷ Y) ▷ Y ⊗≫
            ((Yᘁ : C) ◁ (((β_ Y (Yᘁ : C)).inv ≫ (β_ Y (Yᘁ : C)).hom) ≫ ε_ Y (Yᘁ : C))) ▷ Y ⊗≫
              ε_ Y (Yᘁ : C) := by
        rw [Iso.inv_hom_id, braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ▷ Y ⊗≫
          ((Yᘁ : C) ◁ (β_ (Yᘁ : C) Y).inv ≫ (β_ ((Yᘁ : C) ⊗ Y) (Yᘁ : C)).inv) ▷ Y ⊗≫
            ((Yᘁ : C) ◁ ((β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C))) ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ (E.antipode ≫ E.π Y) ≫ (β_ (Y ⊗ (Yᘁ : C)) (Yᘁ : C)).inv) ▷ Y ⊗≫
          ((β_ (Yᘁ : C) Y).inv ▷ (Yᘁ : C)) ▷ Y ⊗≫
            ((Yᘁ : C) ◁ ((β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C))) ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [braiding_inv_naturality_right]; monoidal
    _ = _ := by
        rw [← hg]; monoidal

omit [BraidedCategory C] [RibbonCategory C] in
/-- Morphisms into an object are determined by their composites with the evaluation. -/
theorem hom_ext_evaluation {M X : C} {f g : M ⟶ X}
    (h : (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C)) : f = g := by
  have hz : ∀ q : M ⟶ X, q = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ M ⊗≫
      X ◁ ((Xᘁ : C) ◁ q ≫ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := fun q => by
    symm
    calc _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ M ≫ (X ⊗ (Xᘁ : C)) ◁ q) ⊗≫ X ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = q ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = q := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [hz f, hz g, h]

/-- An endomorphism of the end which acts as the transpose of the action on the dual is the
antipode. -/
theorem eq_antipode {S : E.obj ⟶ E.obj} (hS : ∀ X : C, (Xᘁ : C) ◁ (S ▷ X ≫ E.action X) ≫
    ε_ X (Xᘁ : C) = (α_ _ _ _).inv ≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X ≫
      ε_ X (Xᘁ : C)) : S = E.antipode :=
  E.hom_ext_action fun X => hom_ext_evaluation ((hS X).trans (E.antipode_evaluation X).symm)

/-- The antipode is a left inverse of the identity for convolution. -/
theorem antipode_left : E.comul ≫ E.antipode ▷ E.obj ≫ E.mul = E.counit ≫ E.one := by
  obtain ⟨S, hS, hev⟩ := E.exists_antipode_evaluation
  rwa [E.eq_antipode hev] at hS

/-- The antipode followed by the action is the action on the dual between a coevaluation and an
evaluation. -/
theorem antipode_action (X : C) : E.antipode ▷ X ≫ E.action X =
    𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (E.obj ⊗ X) ⊗≫
      X ◁ (((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (E.obj ⊗ X) ⊗≫
        X ◁ ((α_ _ _ _).inv ≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X ≫
          ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ (E.obj ⊗ X) ≫
          (X ⊗ (Xᘁ : C)) ◁ (E.antipode ▷ X ≫ E.action X)) ⊗≫ X ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← E.antipode_evaluation]; monoidal
    _ = (E.antipode ▷ X ≫ E.action X) ⊗≫
          (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The antipode is a right inverse of the identity for convolution. -/
theorem antipode_right : E.comul ≫ E.obj ◁ E.antipode ≫ E.mul = E.counit ≫ E.one := by
  refine E.hom_ext_action fun X => ?_
  simp only [comp_whiskerRight, Category.assoc, E.mul_action, E.one_action]
  have hn := E.action_naturality (η_ X (Xᘁ : C))
  rw [E.counit_action, E.comul_action] at hn
  simp only [Category.assoc] at hn
  have hb : η_ X (Xᘁ : C) ▷ E.obj ⊗≫ X ◁ (β_ E.obj (Xᘁ : C)).inv =
      𝟙 _ ⊗≫ E.obj ◁ η_ X (Xᘁ : C) ⊗≫ (β_ E.obj X).hom ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ ((β_ E.obj (𝟙_ C)).hom ≫ η_ X (Xᘁ : C) ▷ E.obj) ⊗≫
          X ◁ (β_ E.obj (Xᘁ : C)).inv ⊗≫ 𝟙 _ := by
            rw [braiding_tensorUnit_right]; monoidal
      _ = 𝟙 _ ⊗≫ E.obj ◁ η_ X (Xᘁ : C) ⊗≫ (β_ E.obj X).hom ▷ (Xᘁ : C) ⊗≫
            X ◁ ((β_ E.obj (Xᘁ : C)).hom ≫ (β_ E.obj (Xᘁ : C)).inv) ⊗≫ 𝟙 _ := by
            rw [← braiding_naturality_right, braiding_tensor_right_hom]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  calc E.comul ▷ X ≫ (E.obj ◁ E.antipode) ▷ X ≫ (α_ _ _ _).hom ≫
        E.obj ◁ E.action X ≫ E.action X
      = E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ (E.antipode ▷ X ≫ E.action X) ≫ E.action X := by
        monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ X ⊗≫ E.obj ◁ (η_ X (Xᘁ : C) ▷ E.obj ⊗≫
          X ◁ (β_ E.obj (Xᘁ : C)).inv) ▷ X ⊗≫ (E.obj ⊗ X) ◁ (E.action (Xᘁ : C) ▷ X) ⊗≫
          ((E.obj ⊗ X) ◁ ε_ X (Xᘁ : C) ≫ E.action X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [E.antipode_action]; monoidal
    _ = 𝟙 _ ⊗≫ ((E.comul ▷ 𝟙_ C ≫ (E.obj ⊗ E.obj) ◁ η_ X (Xᘁ : C)) ≫
          tensorμ E.obj E.obj X (Xᘁ : C) ≫ (E.action X ⊗ₘ E.action (Xᘁ : C))) ▷ X ⊗≫
          X ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, hb, MonoidalCategory.tensorHom_def']
        simp only [tensorμ]
        monoidal
    _ = 𝟙 _ ⊗≫ E.counit ▷ X ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
        rw [hn]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end CategoryTheory.RibbonCategory.LyubashenkoEnd
