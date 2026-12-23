import Canon.Lemmas.StringNet.ThreadCompose
import Canon.Lemmas.StringNet.LoopSlide
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.StringNet.Plaquette

/-!
# Composition of the loop operators

Adding loops coloured `b v` around the vertices and then loops coloured `a v` gives the same
class in the string-net space as adding loops coloured `b v ⊗ a v`: the second loop around a
vertex is nearer to it than the first, and two parallel strands are one strand coloured by
the tensor product.

## Main results

* `StringNet.loops_comp`: `loops a ∘ₗ loops b = loops (fun v => b v ⊗ a v)`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation of a tensor product, read through the identification of the dual of a
tensor product with the product of the duals, is the coevaluation of the second factor
inserted in the coevaluation of the first. -/
theorem coevaluation_comp_rightDualTensorIso (X Y : C) :
    η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
      nestCorner (η_ X (Xᘁ : C)) (η_ Y (Yᘁ : C)) := by
  have h := Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv
    (HasRightDual.exact (X := X ⊗ Y))
    (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
  have h' : η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
      η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
    rw [← h, Category.assoc, ← whiskerLeft_comp]
    dsimp only [rightDualTensorIso]
    rw [Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rw [h', ExactPairing.tensor_coevaluation]
  dsimp only [nestCorner, insertCorner]
  monoidal

/-- The evaluation of a tensor product, read through the identification of the dual of a
tensor product with the product of the duals, contracts the first factor and then the
second. -/
theorem rightDualTensorIso_comp_nestEval (X Y : C) :
    (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ nestEval (ε_ Y (Yᘁ : C)) (ε_ X (Xᘁ : C)) =
      ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) := by
  have h := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (HasRightDual.exact (X := X ⊗ Y))
    (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
  rw [← h, ExactPairing.tensor_evaluation]
  dsimp only [nestEval, rightDualTensorIso]
  monoidal

variable [PivotalCategoryB C]

/-- The pivotal coevaluation of a tensor product, read through the identification of the dual
of a tensor product with the product of the duals, is the pivotal coevaluation of the first
factor inserted in that of the second. -/
theorem pivotalCoevaluation_comp_rightDualTensorIso (X Y : C) :
    pivotalCoevaluation (X ⊗ Y) ≫ (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      nestCorner (pivotalCoevaluation Y) (pivotalCoevaluation X) := by
  have h := PivotalCategoryB.leftDualPairing_tensor_coevaluation X Y
  rw [PivotalCategoryB.leftDualPairing_coevaluation] at h
  refine h.trans ?_
  let _ := PivotalCategoryB.leftDualPairing X
  let _ := PivotalCategoryB.leftDualPairing Y
  rw [ExactPairing.tensor_coevaluation, PivotalCategoryB.leftDualPairing_coevaluation,
    PivotalCategoryB.leftDualPairing_coevaluation]
  dsimp only [nestCorner, insertCorner, pivotalCoevaluation]
  monoidal

/-- The pivotal evaluation of a tensor product, read through the identification of the dual
of a tensor product with the product of the duals, contracts the second factor and then the
first. -/
theorem rightDualTensorIso_inv_comp_pivotalEvaluation (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ pivotalEvaluation (X ⊗ Y) =
      (α_ X Y ((Yᘁ : C) ⊗ (Xᘁ : C))).hom ≫
        X ◁ ((α_ Y (Yᘁ : C) (Xᘁ : C)).inv ≫ pivotalEvaluation Y ▷ (Xᘁ : C) ≫
          (λ_ (Xᘁ : C)).hom) ≫ pivotalEvaluation X := by
  have h := PivotalCategoryB.leftDualPairing_tensor_evaluation X Y
  rw [PivotalCategoryB.leftDualPairing_evaluation] at h
  refine h.trans ?_
  let _ := PivotalCategoryB.leftDualPairing X
  let _ := PivotalCategoryB.leftDualPairing Y
  rw [ExactPairing.tensor_evaluation, PivotalCategoryB.leftDualPairing_evaluation,
    PivotalCategoryB.leftDualPairing_evaluation]
  dsimp only [pivotalEvaluation]
  monoidal

/-- The regrouping of the colour of a strand between two pairs of loops: the strand between
loops coloured by tensor products is the strand between the first loops, between the second
loops. -/
def nestLeg (Hb Ha Z Tb Ta : C) :
    (((Hb ⊗ Ha)ᘁ : C) ⊗ Z) ⊗ (Tb ⊗ Ta) ≅ ((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta where
  hom := ((rightDualTensorIso Hb Ha).hom ▷ Z) ▷ (Tb ⊗ Ta) ≫
    (flatten (Haᘁ : C) (Hbᘁ : C) Z Tb Ta).inv
  inv := (flatten (Haᘁ : C) (Hbᘁ : C) Z Tb Ta).hom ≫
    ((rightDualTensorIso Hb Ha).inv ▷ Z) ▷ (Tb ⊗ Ta)
  hom_inv_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, id_whiskerRight]
  inv_hom_id := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

/-- The pairing `negPairing` as the contraction of the three pairs of strands one after the
other. -/
theorem negPairing_eq (T Z H : C) :
    negPairing T Z H =
      𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ pivotalEvaluation H ▷ (Z ⊗ T) ⊗≫
        (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
  dsimp only [negPairing]
  monoidal

/-- The pairings `negPairing` of a strand between two pairs of loops: contracting with the
loops coloured by tensor products is contracting with the first loops and then with the second
loops. -/
theorem negPairing_tensor (Tb Ta Z Hb Ha : C) :
    (((rightDualTensorIso Tb Ta).hom ▷ (Zᘁ : C)) ▷ (Hb ⊗ Ha) ≫
          (flatten (Taᘁ : C) (Tbᘁ : C) (Zᘁ : C) Hb Ha).inv ≫
          ((Taᘁ : C) ◁ negConv Tb Z Hb) ▷ Ha) ▷
          (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta) ≫
        negPairing Ta (((Hbᘁ : C) ⊗ Z) ⊗ Tb) Ha =
      ((((Tb ⊗ Ta)ᘁ : C) ⊗ (Zᘁ : C)) ⊗ (Hb ⊗ Ha)) ◁ (nestLeg Hb Ha Z Tb Ta).inv ≫
        negPairing (Tb ⊗ Ta) Z (Hb ⊗ Ha) := by
  have hL : (((rightDualTensorIso Tb Ta).hom ▷ (Zᘁ : C)) ▷ (Hb ⊗ Ha) ≫
          (flatten (Taᘁ : C) (Tbᘁ : C) (Zᘁ : C) Hb Ha).inv ≫
          ((Taᘁ : C) ◁ negConv Tb Z Hb) ▷ Ha) ▷
          (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta) ≫
        negPairing Ta (((Hbᘁ : C) ⊗ Z) ⊗ Tb) Ha =
      𝟙 _ ⊗≫ (rightDualTensorIso Tb Ta).hom ▷
            (((Zᘁ : C) ⊗ (Hb ⊗ Ha)) ⊗ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)) ⊗≫
          ((Taᘁ : C) ⊗ (((Tbᘁ : C) ⊗ (Zᘁ : C)) ⊗ Hb)) ◁ pivotalEvaluation Ha ▷
            ((((Hbᘁ : C) ⊗ Z) ⊗ Tb) ⊗ Ta) ⊗≫
          ((Taᘁ : C) ⊗ ((Tbᘁ : C) ⊗ (Zᘁ : C))) ◁ pivotalEvaluation Hb ▷ ((Z ⊗ Tb) ⊗ Ta) ⊗≫
          ((Taᘁ : C) ⊗ (Tbᘁ : C)) ◁ ε_ Z (Zᘁ : C) ▷ (Tb ⊗ Ta) ⊗≫
          (Taᘁ : C) ◁ ε_ Tb (Tbᘁ : C) ▷ Ta ⊗≫ ε_ Ta (Taᘁ : C) := by
    calc
      _ = 𝟙 _ ⊗≫ (rightDualTensorIso Tb Ta).hom ▷
              (((Zᘁ : C) ⊗ (Hb ⊗ Ha)) ⊗ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)) ⊗≫
            (Taᘁ : C) ◁ (negConv Tb Z Hb ▷ ((Ha ⊗ (Haᘁ : C)) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ≫
              ((((Hbᘁ : C) ⊗ Z) ⊗ Tb)ᘁ : C) ◁
                (pivotalEvaluation Ha ▷ (((Hbᘁ : C) ⊗ Z) ⊗ Tb))) ▷ Ta ⊗≫
            (Taᘁ : C) ◁ ε_ (((Hbᘁ : C) ⊗ Z) ⊗ Tb) ((((Hbᘁ : C) ⊗ Z) ⊗ Tb)ᘁ : C) ▷ Ta ⊗≫
            ε_ Ta (Taᘁ : C) := by
        rw [negPairing_eq]
        dsimp only [flatten]
        monoidal
      _ = 𝟙 _ ⊗≫ (rightDualTensorIso Tb Ta).hom ▷
              (((Zᘁ : C) ⊗ (Hb ⊗ Ha)) ⊗ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)) ⊗≫
            (Taᘁ : C) ◁ ((((Tbᘁ : C) ⊗ (Zᘁ : C)) ⊗ Hb) ◁
                (pivotalEvaluation Ha ▷ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ≫
              negConv Tb Z Hb ▷ (𝟙_ C ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb))) ▷ Ta ⊗≫
            (Taᘁ : C) ◁ ε_ (((Hbᘁ : C) ⊗ Z) ⊗ Tb) ((((Hbᘁ : C) ⊗ Z) ⊗ Tb)ᘁ : C) ▷ Ta ⊗≫
            ε_ Ta (Taᘁ : C) := by
        rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (rightDualTensorIso Tb Ta).hom ▷
              (((Zᘁ : C) ⊗ (Hb ⊗ Ha)) ⊗ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)) ⊗≫
            ((Taᘁ : C) ⊗ (((Tbᘁ : C) ⊗ (Zᘁ : C)) ⊗ Hb)) ◁ pivotalEvaluation Ha ▷
              ((((Hbᘁ : C) ⊗ Z) ⊗ Tb) ⊗ Ta) ⊗≫
            (Taᘁ : C) ◁ (negConv Tb Z Hb ▷ (((Hbᘁ : C) ⊗ Z) ⊗ Tb) ≫
              ε_ (((Hbᘁ : C) ⊗ Z) ⊗ Tb) ((((Hbᘁ : C) ⊗ Z) ⊗ Tb)ᘁ : C)) ▷ Ta ⊗≫
            ε_ Ta (Taᘁ : C) := by
        monoidal
      _ = _ := by
        rw [negConv_whiskerRight_comp_evaluation, negPairing_eq]
        monoidal
  have hR : ((((Tb ⊗ Ta)ᘁ : C) ⊗ (Zᘁ : C)) ⊗ (Hb ⊗ Ha)) ◁ (nestLeg Hb Ha Z Tb Ta).inv ≫
        negPairing (Tb ⊗ Ta) Z (Hb ⊗ Ha) =
      𝟙 _ ⊗≫ (rightDualTensorIso Tb Ta).hom ▷
            (((Zᘁ : C) ⊗ (Hb ⊗ Ha)) ⊗ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)) ⊗≫
          ((Taᘁ : C) ⊗ (((Tbᘁ : C) ⊗ (Zᘁ : C)) ⊗ Hb)) ◁ pivotalEvaluation Ha ▷
            ((((Hbᘁ : C) ⊗ Z) ⊗ Tb) ⊗ Ta) ⊗≫
          ((Taᘁ : C) ⊗ ((Tbᘁ : C) ⊗ (Zᘁ : C))) ◁ pivotalEvaluation Hb ▷ ((Z ⊗ Tb) ⊗ Ta) ⊗≫
          ((Taᘁ : C) ⊗ (Tbᘁ : C)) ◁ ε_ Z (Zᘁ : C) ▷ (Tb ⊗ Ta) ⊗≫
          (Taᘁ : C) ◁ ε_ Tb (Tbᘁ : C) ▷ Ta ⊗≫ ε_ Ta (Taᘁ : C) := by
    calc
      _ = 𝟙 _ ⊗≫ (((Tb ⊗ Ta)ᘁ : C) ⊗ (Zᘁ : C)) ◁
              ((Hb ⊗ Ha) ◁ (rightDualTensorIso Hb Ha).inv ≫ pivotalEvaluation (Hb ⊗ Ha)) ▷
              (Z ⊗ (Tb ⊗ Ta)) ⊗≫
            ((Tb ⊗ Ta)ᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ (Tb ⊗ Ta) ⊗≫
            ε_ (Tb ⊗ Ta) ((Tb ⊗ Ta)ᘁ : C) := by
        rw [negPairing_eq]
        dsimp only [nestLeg, flatten]
        monoidal
      _ = 𝟙 _ ⊗≫ (((Tb ⊗ Ta)ᘁ : C) ◁
              (𝟙 _ ⊗≫ (Zᘁ : C) ◁ ((α_ Hb Ha ((Haᘁ : C) ⊗ (Hbᘁ : C))).hom ≫
                  Hb ◁ ((α_ Ha (Haᘁ : C) (Hbᘁ : C)).inv ≫ pivotalEvaluation Ha ▷ (Hbᘁ : C) ≫
                    (λ_ (Hbᘁ : C)).hom) ≫ pivotalEvaluation Hb) ▷ (Z ⊗ (Tb ⊗ Ta)) ⊗≫
                ε_ Z (Zᘁ : C) ▷ (Tb ⊗ Ta) ⊗≫ 𝟙 _ :
                ((Zᘁ : C) ⊗ (Hb ⊗ Ha)) ⊗ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta) ⟶
                  Tb ⊗ Ta) ≫
              (rightDualTensorIso Tb Ta).hom ▷ (Tb ⊗ Ta)) ⊗≫
            nestEval (ε_ Ta (Taᘁ : C)) (ε_ Tb (Tbᘁ : C)) := by
        rw [rightDualTensorIso_inv_comp_pivotalEvaluation, ← rightDualTensorIso_comp_nestEval Tb Ta]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        dsimp only [nestEval]
        monoidal
  exact hL.trans hR.symm

/-- The identification `negConv` of a strand between two pairs of loops: for the loops
coloured by tensor products it is the identification for the first loops followed by that for
the second loops. -/
theorem negConv_tensor (Tb Ta Z Hb Ha : C) :
    ((rightDualTensorIso Tb Ta).hom ▷ (Zᘁ : C)) ▷ (Hb ⊗ Ha) ≫
        (flatten (Taᘁ : C) (Tbᘁ : C) (Zᘁ : C) Hb Ha).inv ≫
        ((Taᘁ : C) ◁ negConv Tb Z Hb) ▷ Ha ≫ negConv Ta (((Hbᘁ : C) ⊗ Z) ⊗ Tb) Ha =
      negConv (Tb ⊗ Ta) Z (Hb ⊗ Ha) ≫ (nestLeg Hb Ha Z Tb Ta).invᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq
    (B := ((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)
  have hL : (((rightDualTensorIso Tb Ta).hom ▷ (Zᘁ : C)) ▷ (Hb ⊗ Ha) ≫
        (flatten (Taᘁ : C) (Tbᘁ : C) (Zᘁ : C) Hb Ha).inv ≫
        ((Taᘁ : C) ◁ negConv Tb Z Hb) ▷ Ha ≫ negConv Ta (((Hbᘁ : C) ⊗ Z) ⊗ Tb) Ha) ▷
          (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta) ≫
        ε_ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)
          ((((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)ᘁ : C) =
      (((rightDualTensorIso Tb Ta).hom ▷ (Zᘁ : C)) ▷ (Hb ⊗ Ha) ≫
          (flatten (Taᘁ : C) (Tbᘁ : C) (Zᘁ : C) Hb Ha).inv ≫
          ((Taᘁ : C) ◁ negConv Tb Z Hb) ▷ Ha) ▷
          (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta) ≫
        negPairing Ta (((Hbᘁ : C) ⊗ Z) ⊗ Tb) Ha := by
    rw [← negConv_whiskerRight_comp_evaluation]
    simp only [comp_whiskerRight, Category.assoc]
  have hR : (negConv (Tb ⊗ Ta) Z (Hb ⊗ Ha) ≫ (nestLeg Hb Ha Z Tb Ta).invᘁ) ▷
          (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta) ≫
        ε_ (((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)
          ((((Haᘁ : C) ⊗ (((Hbᘁ : C) ⊗ Z) ⊗ Tb)) ⊗ Ta)ᘁ : C) =
      ((((Tb ⊗ Ta)ᘁ : C) ⊗ (Zᘁ : C)) ⊗ (Hb ⊗ Ha)) ◁ (nestLeg Hb Ha Z Tb Ta).inv ≫
        negPairing (Tb ⊗ Ta) Z (Hb ⊗ Ha) := by
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, negConv_whiskerRight_comp_evaluation]
  rw [hL, hR, negPairing_tensor]

end Pairing

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V : Type t}

omit [PivotalCategoryB C] in
/-- The regrouping of a strand between two pairs of loops commutes with a change of the names
of the two vertices. -/
theorem nestLeg_cast (a b : V → C) (Z : C) (vH vT : V) {v w : V} (hv : v = vH) (hw : w = vT)
    (h₁ : ((b vH)ᘁ ⊗ Z) ⊗ b vT = ((b v)ᘁ ⊗ Z) ⊗ b w)
    (h₂ : ((a vH)ᘁ ⊗ (((b v)ᘁ ⊗ Z) ⊗ b w)) ⊗ a vT = ((a v)ᘁ ⊗ (((b v)ᘁ ⊗ Z) ⊗ b w)) ⊗ a w)
    (h₃ : (((b vH ⊗ a vH)ᘁ : C) ⊗ Z) ⊗ (b vT ⊗ a vT) =
      (((b v ⊗ a v)ᘁ : C) ⊗ Z) ⊗ (b w ⊗ a w)) :
    (((rightDualTensorIso (b vH) (a vH)).hom ▷ Z) ⊗ₘ 𝟙 (b vT ⊗ a vT)) ≫
        (flatten ((a vH)ᘁ) ((b vH)ᘁ) Z (b vT) (a vT)).inv ≫
        ((a vH)ᘁ ◁ eqToHom h₁) ▷ a vT ≫ eqToHom h₂ =
      eqToHom h₃ ≫ (nestLeg (b v) (a v) Z (b w) (a w)).hom := by
  subst hv hw
  simp only [eqToHom_refl, whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    tensorHom_id, nestLeg]

/-- The identification `negConv` of a strand between two pairs of loops, up to a change of the
names of the two vertices. -/
theorem negConv_tensor_cast (a b : V → C) (Z : C) (vT vH : V) {v w : V} (hv : v = vH)
    (hw : w = vT)
    (h₁ : ((((b vH)ᘁ ⊗ Z) ⊗ b vT)ᘁ : C) = ((((b v)ᘁ ⊗ Z) ⊗ b w)ᘁ : C))
    (h₂ : ((((a vH)ᘁ ⊗ (((b v)ᘁ ⊗ Z) ⊗ b w)) ⊗ a vT)ᘁ : C) =
      ((((a v)ᘁ ⊗ (((b v)ᘁ ⊗ Z) ⊗ b w)) ⊗ a w)ᘁ : C))
    (h₃ : (((((b vH ⊗ a vH)ᘁ : C) ⊗ Z) ⊗ (b vT ⊗ a vT))ᘁ : C) =
      (((((b v ⊗ a v)ᘁ : C) ⊗ Z) ⊗ (b w ⊗ a w))ᘁ : C)) :
    (((rightDualTensorIso (b vT) (a vT)).hom ▷ (Zᘁ : C)) ⊗ₘ 𝟙 (b vH ⊗ a vH)) ≫
        (flatten ((a vT)ᘁ) ((b vT)ᘁ) (Zᘁ : C) (b vH) (a vH)).inv ≫
        ((a vT)ᘁ ◁ (negConv (b vT) Z (b vH) ≫ eqToHom h₁)) ▷ a vH ≫
        negConv (a vT) (((b v)ᘁ ⊗ Z) ⊗ b w) (a vH) ≫ eqToHom h₂ =
      (negConv (b vT ⊗ a vT) Z (b vH ⊗ a vH) ≫ eqToHom h₃) ≫
        (nestLeg (b v) (a v) Z (b w) (a w)).invᘁ := by
  subst hv hw
  simp only [eqToHom_refl, Category.comp_id, tensorHom_id]
  exact negConv_tensor (b w) (a w) Z (b v) (a v)

omit [PivotalCategoryB C] in
/-- The evaluation that closes the loop around a vertex, for a pair of loops, up to a change
of the name of the side at which the loop is closed. -/
theorem nestEval_cast {ι : Type t} (u w : ι → C) (i : ι) {j : ι} (h : j = i) :
    ((rightDualTensorIso (u j) (w j)).hom ⊗ₘ 𝟙 (u i ⊗ w i)) ≫
        nestEval (eqToHom (congrArg (fun x => (w x)ᘁ ⊗ w i) h) ≫ ε_ (w i) ((w i)ᘁ))
          (eqToHom (congrArg (fun x => (u x)ᘁ ⊗ u i) h) ≫ ε_ (u i) ((u i)ᘁ)) =
      eqToHom (congrArg (fun x => ((u x ⊗ w x)ᘁ : C) ⊗ (u i ⊗ w i)) h) ≫
        ε_ (u i ⊗ w i) ((u i ⊗ w i)ᘁ) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, tensorHom_id]
  exact rightDualTensorIso_comp_nestEval (u j) (w j)

/-- A vertex dressed by pairs of loops is the vertex dressed by the loops coloured by the
tensor products, up to the identification of the dual of a tensor product with the product of
the duals on every leg. -/
theorem dressWord_tensor {ι : Type t} {A : ι → C} (s : ι → ι) (u w : ι → C) (n : ℕ) (i : ι)
    (h : s^[n] i = i) (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord (A := A) (P := fun j => (w j)ᘁ ⊗ (u j)ᘁ) (S := fun j => u (s j) ⊗ w (s j)) s
        (fun j => nestCorner (η_ (u (s j)) ((u (s j))ᘁ)) (η_ (w (s j)) ((w (s j))ᘁ))) n i
        (nestCorner (pivotalCoevaluation (w i)) (pivotalCoevaluation (u i)))
        (nestEval (eqToHom (congrArg (fun x => (w x)ᘁ ⊗ w i) h) ≫ ε_ (w i) ((w i)ᘁ))
          (eqToHom (congrArg (fun x => (u x)ᘁ ⊗ u i) h) ≫ ε_ (u i) ((u i)ᘁ))) ψ =
      dressWord (A := A) (P := fun j => ((u j ⊗ w j)ᘁ : C)) (S := fun j => u (s j) ⊗ w (s j)) s
          (fun j => η_ (u (s j) ⊗ w (s j)) ((u (s j) ⊗ w (s j))ᘁ)) n i
          (pivotalCoevaluation (u i ⊗ w i))
          (eqToHom (congrArg (fun x => ((u x ⊗ w x)ᘁ : C) ⊗ (u i ⊗ w i)) h) ≫
            ε_ (u i ⊗ w i) ((u i ⊗ w i)ᘁ)) ψ ≫
        listMap (fun j => ((rightDualTensorIso (u j) (w j)).hom ▷ A j) ⊗ₘ 𝟙 (u (s j) ⊗ w (s j)))
          (List.iterate s i n) := by
  have hκ : (fun j => η_ (u (s j) ⊗ w (s j)) ((u (s j) ⊗ w (s j))ᘁ) ≫
      (𝟙 (u (s j) ⊗ w (s j)) ⊗ₘ (rightDualTensorIso (u (s j)) (w (s j))).hom)) =
      fun j => nestCorner (η_ (u (s j)) ((u (s j))ᘁ)) (η_ (w (s j)) ((w (s j))ᘁ)) :=
    funext fun j => by rw [id_tensorHom, coevaluation_comp_rightDualTensorIso]
  rw [← hκ]
  exact (dressWord_natural_strand (A := A) (P := fun j => ((u j ⊗ w j)ᘁ : C))
    (P₂ := fun j => (w j)ᘁ ⊗ (u j)ᘁ) (S := fun j => u (s j) ⊗ w (s j))
    (S₂ := fun j => u (s j) ⊗ w (s j)) s
    (fun j => η_ (u (s j) ⊗ w (s j)) ((u (s j) ⊗ w (s j))ᘁ))
    (fun j => (rightDualTensorIso (u j) (w j)).hom) (fun j => 𝟙 (u (s j) ⊗ w (s j))) n i
    (𝟙 (u i ⊗ w i)) _ _ _ _
    (by rw [tensorHom_id, pivotalCoevaluation_comp_rightDualTensorIso])
    (nestEval_cast u w i h) ψ).symm

end Cast

section Conv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The morphism that an isomorphism of objects induces on a signed strand: the isomorphism
itself for the sign `true`, the dual of its inverse for the sign `false`. -/
def signedHom : ∀ (s : Bool) {X Y : C} (_ : X ≅ Y), signed s X ⟶ signed s Y
  | true, _, _, g => g.hom
  | false, _, _, g => g.invᘁ

/-- The identification of a signed strand with the strand that occurs in the slide relation for
an isomorphism. -/
def signedToMixedIso : ∀ (s : Bool) {X Y : C} (_ : X ≅ Y), signed s X ⟶ mixed s X Y
  | true, X, _, _ => 𝟙 X
  | false, _, _, g => g.invᘁ

omit [PivotalCategoryB C] in
/-- The identification with the strand of the slide relation, followed by the morphism towards
the source colour, is the identity. -/
theorem signedToMixedIso_comp_toSource : ∀ (s : Bool) {X Y : C} (g : X ≅ Y),
    signedToMixedIso s g ≫ toSource s g.hom = 𝟙 (signed s X)
  | true, X, _, _ => Category.comp_id (𝟙 X)
  | false, _, _, g => by
    change g.invᘁ ≫ g.homᘁ = 𝟙 _
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]

omit [PivotalCategoryB C] in
/-- The identification with the strand of the slide relation, followed by the morphism towards
the target colour, is the morphism induced by the isomorphism. -/
theorem signedToMixedIso_comp_toTarget : ∀ (s : Bool) {X Y : C} (g : X ≅ Y),
    signedToMixedIso s g ≫ toTarget s g.hom = signedHom s g
  | true, _, _, g => Category.id_comp g.hom
  | false, _, _, g => Category.comp_id (g.invᘁ)

/-- The colour of a strand after loops coloured `b v` and then loops coloured `a v` have been
added is the colour of the strand after loops coloured `b v ⊗ a v` have been added. -/
noncomputable def loopColourNest (a b : V → C) (X : E → C) (e : E) :
    loopColour o (fun v => b v ⊗ a v) X e ≅ loopColour o a (loopColour o b X) e :=
  nestLeg (b (M.vert (posDart M o e))) (a (M.vert (posDart M o e))) (X e)
    (b (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e))))
    (a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e))))

/-- The identifications of a dressed leg with a leg of the graph with loops, for loops added
twice and for loops coloured by the tensor products. -/
theorem loopConvAux_nest (a b : V → C) (X : E → C) (d : D) :
    ∀ (s : Bool) (h : o.1 d = s),
      (((rightDualTensorIso (b (M.vert d)) (a (M.vert d))).hom ▷ signed s (X (M.edge d))) ⊗ₘ
            𝟙 (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
          (flatten ((a (M.vert d))ᘁ) ((b (M.vert d))ᘁ) (signed s (X (M.edge d)))
            (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))).inv ≫
          ((a (M.vert d))ᘁ ◁ loopConvAux o b X d s h) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          loopConvAux o a (loopColour o b X) d s h =
        loopConvAux o (fun v => b v ⊗ a v) X d s h ≫
          signedHom s (loopColourNest o a b X (M.edge d))
  | true, h => by
    have hp := posDart_edge_of_pos M o h
    exact nestLeg_cast a b (X (M.edge d)) (M.vert d) (M.vert ((M.rot⁻¹ * M.flip) d))
      (by rw [hp]) (by rw [hp]) (by rw [hp]) (by rw [hp]) (by rw [hp])
  | false, h => by
    have hv : M.vert (posDart M o (M.edge d)) = M.vert ((M.rot⁻¹ * M.flip) d) := by
      rw [posDart_edge_of_neg M o h, vert_flip_eq_vert_next]
    have hw : M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d))) = M.vert d := by
      rw [posDart_edge_of_neg M o h, vert_next_flip]
    exact negConv_tensor_cast a b (X (M.edge d)) (M.vert d) (M.vert ((M.rot⁻¹ * M.flip) d))
      hv hw (by rw [hv, hw]) (by rw [hv, hw]) (by rw [hv, hw])

/-- The vertex of a graph after loops coloured `b v` and then loops coloured `a v` have been
added is the vertex after loops coloured `b v ⊗ a v` have been added, up to the regrouping of
the colours of the strands. -/
theorem cornerVertex_cornerVertex (a b : V → C) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (loopColour o b X) f
        (cornerVertex o base b (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ) =
      cornerVertex o base (fun v => b v ⊗ a v)
          (fun d => η_ (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
            a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ ≫
        listMap (fun d => signedHom (o.1 d) (loopColourNest o a b X (M.edge d)))
          (walk M (base f)) := by
  have hleg : ∀ d : D,
      (((rightDualTensorIso (b (M.vert d)) (a (M.vert d))).hom ▷ leg M o X d) ⊗ₘ
            𝟙 (b (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))) ≫
          (flatten ((a (M.vert d))ᘁ) ((b (M.vert d))ᘁ) (leg M o X d)
            (b (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))).inv ≫
          ((a (M.vert d))ᘁ ◁ loopConv o b X d) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          loopConv o a (loopColour o b X) d =
        loopConv o (fun v => b v ⊗ a v) X d ≫
          signedHom (o.1 d) (loopColourNest o a b X (M.edge d)) :=
    fun d => loopConvAux_nest o a b X d (o.1 d) rfl
  dsimp only [cornerVertex, cornerDress]
  rw [dressWord_natural_leg, dressWord_dressWord]
  have key := dressWord_tensor (A := leg M o X) (⇑(M.rot⁻¹ * M.flip)) (fun d => b (M.vert d))
    (fun d => a (M.vert d)) (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
    (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f)) ψ
  rw [key]
  simp only [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  exact hleg d

end Conv

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The class of a coloured graph does not change when the colours of the strands are replaced
by isomorphic ones and the isomorphisms are absorbed in the vertices. -/
theorem mk_comp_signedHom {X Y : E → C} (g : ∀ e, X e ≅ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base X ψ =
      mk k M o base Y (fun f => ψ f ≫
        listMap (fun d => signedHom (o.1 d) (g (M.edge d))) (walk M (base f))) := by
  have h := mk_slide (k := k) (M := M) (o := o) (base := base) (fun e => (g e).hom)
    (fun f => ψ f ≫ listMap (fun d => signedToMixedIso (o.1 d) (g (M.edge d))) (walk M (base f)))
  simp only [Category.assoc, ← listMap_comp, signedToMixedIso_comp_toSource,
    signedToMixedIso_comp_toTarget, listMap_id, Category.comp_id] at h
  exact h

/-- Adding loops coloured `b v` around the vertices and then loops coloured `a v` is adding
loops coloured `b v ⊗ a v`. -/
theorem loops_comp (a b : V → C) :
    loops k M o base a ∘ₗ loops k M o base b = loops k M o base (fun v => b v ⊗ a v) := by
  apply hom_ext
  intro X ψ
  rw [LinearMap.comp_apply]
  dsimp only [loops, cornerLoops]
  rw [lift_mk, lift_mk, lift_mk]
  rw [mk_comp_signedHom o base (loopColourNest o a b X)]
  congr 1
  funext f
  exact cornerVertex_cornerVertex o base a b X f (ψ f)

end Space

end StringNet
