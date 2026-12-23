/-
A strand next to one loop, seen from both of its ends.
-/
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.StringNet.LoopStrandSlide
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.NegConvRotation

/-!
# A strand next to one loop

A strand coloured `Z` with a loop coloured `κ` at one of its ends and the unit loop at the other
is a strand coloured `Z ⊗ κ` or `κᘁ ⊗ Z`.  The identification of the strand seen from its other
end, `StringNet.negConv`, becomes the dual of a tensor product.  So two morphisms on the strand,
one for each end, are one morphism and its mate.

## Main definitions

* `ShortProofs.TuraevViroExtended.startLoopIso`, `endLoopIso`: a strand with a loop at one end.
* `ShortProofs.TuraevViroExtended.turnedLoopIso`: the same strand from the other end.

## Main results

* `ShortProofs.TuraevViroExtended.negConv_comp_endLoopIso`, `negConv_comp_startLoopIso`: the
  identification from the other end.
* `ShortProofs.TuraevViroExtended.nestCorner_comp_endMate`, `nestCorner_comp_startMate`: the
  strand turned at a corner with a loop.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of a colour equal to the unit object is the unit object. -/
def unitColourIso {H : C} (hH : H = 𝟙_ C) : (Hᘁ : C) ≅ 𝟙_ C :=
  eqToIso (by subst hH; rfl) ≪≫ unitDualIso C

/-- A strand between the unit loop and a loop coloured `κ` at the end of its direction. -/
def endLoopIso {H T κ : C} (hH : H = 𝟙_ C) (hT : T = κ) (Z : C) :
    ((Hᘁ : C) ⊗ Z) ⊗ T ≅ Z ⊗ κ :=
  (whiskerRightIso (unitColourIso hH) Z ≪≫ λ_ Z) ⊗ᵢ eqToIso hT

/-- A strand between a loop coloured `κ` at the start of its direction and the unit loop. -/
def startLoopIso {H T κ : C} (hH : H = κ) (hT : T = 𝟙_ C) (Z : C) :
    ((Hᘁ : C) ⊗ Z) ⊗ T ≅ (κᘁ : C) ⊗ Z :=
  (whiskerRightIso (eqToIso (by subst hH; rfl)) Z ⊗ᵢ eqToIso hT) ≪≫ ρ_ _

variable [PivotalCategoryB C]

/-- The strand `κᘁ ⊗ Z` seen from its other end. -/
def turnedLoopIso (κ Z : C) : (Zᘁ : C) ⊗ κ ≅ (((κᘁ : C) ⊗ Z)ᘁ : C) :=
  whiskerLeftIso (Zᘁ : C) (PivotalCategoryB.pivotalIso κ) ≪≫ (rightDualTensorIso (κᘁ : C) Z).symm

/-- A strand with the loop at the end, seen from the other end. -/
theorem negConv_comp_endLoopIso {H T κ : C} (hH : H = 𝟙_ C) (hT : T = κ) (Z : C) :
    negConv T Z H ≫ (endLoopIso hH hT Z).invᘁ =
      (startLoopIso hT hH (Zᘁ : C)).hom ≫ (rightDualTensorIso Z κ).inv := by
  subst hH hT
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := Z ⊗ T)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, negConv_whiskerRight_comp_evaluation, comp_whiskerRight,
    Category.assoc, rightDualTensorIso_inv_comp_evaluation]
  dsimp only [negPairing, endLoopIso, startLoopIso, unitColourIso, nestEval]
  rw [pivotalEvaluation_unit]
  simp only [eqToIso_refl, Iso.refl_trans, tensorIso_inv, tensorIso_hom, Iso.refl_inv,
    Iso.refl_hom, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    tensorHom_id, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ (((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ (Z ⊗ T))
          ⊗≫ (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by monoidal
    _ = _ := by
      rw [Iso.inv_hom_id]
      monoidal

/-- A strand with the loop at the start, seen from the other end. -/
theorem negConv_comp_startLoopIso {H T κ : C} (hH : H = κ) (hT : T = 𝟙_ C) (Z : C) :
    negConv T Z H ≫ (startLoopIso hH hT Z).invᘁ =
      (endLoopIso hT hH (Zᘁ : C)).hom ≫ (turnedLoopIso κ Z).hom := by
  subst hH hT
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Hᘁ : C) ⊗ Z)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, negConv_whiskerRight_comp_evaluation, comp_whiskerRight,
    Category.assoc]
  dsimp only [turnedLoopIso, negPairing, startLoopIso, endLoopIso, unitColourIso]
  simp only [eqToIso_refl, Iso.refl_trans, tensorIso_inv, tensorIso_hom, Iso.refl_inv,
    Iso.refl_hom, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    tensorHom_id, id_whiskerRight,
    whiskerLeftIso_hom, Iso.symm_hom]
  rw [← unitDualIso_hom_whiskerRight_comp]
  simp only [comp_whiskerRight, Category.assoc, rightDualTensorIso_inv_comp_evaluation]
  dsimp only [nestEval, pivotalEvaluation]
  calc
    _ = 𝟙 _ ⊗≫ (unitDual C ◁ (𝟙 _ ⊗≫
          (((Zᘁ : C) ◁ ((PivotalCategoryB.pivotalIso H).hom ▷ (Hᘁ : C) ≫
            ε_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C))) ▷ Z) ⊗≫ ε_ Z (Zᘁ : C) :
              ((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z) ⟶ 𝟙_ C) ≫ (unitDualIso C).hom ▷ 𝟙_ C) ⊗≫
        𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((unitDualIso C).hom ▷ (((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z)) ≫
          𝟙_ C ◁ (𝟙 _ ⊗≫ (((Zᘁ : C) ◁ ((PivotalCategoryB.pivotalIso H).hom ▷ (Hᘁ : C) ≫
            ε_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C))) ▷ Z) ⊗≫ ε_ Z (Zᘁ : C) :
              ((Zᘁ : C) ⊗ H) ⊗ ((Hᘁ : C) ⊗ Z) ⟶ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

omit [PivotalCategoryB C] in
/-- **The mate at a corner with a loop at the end**: a morphism `γ` into the strand and the
morphism from the other end. -/
theorem nestCorner_comp_endMate {κ Z Z' : C} (γ : Z' ⟶ Z ⊗ κ) :
    nestCorner (η_ Z (Zᘁ : C)) (η_ κ (κᘁ : C)) ≫
        (Z ⊗ κ) ◁ ((rightDualTensorIso Z κ).inv ≫ γᘁ) =
      η_ Z' (Z'ᘁ : C) ≫ γ ▷ (Z'ᘁ : C) := by
  rw [← coevaluation_comp_rightDualTensorIso, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id_assoc, coevaluation_comp_rightAdjointMate]

/-- **The mate at a corner with a loop at the start**: a morphism `β` out of the strand and the
morphism from the other end. -/
theorem nestCorner_comp_startMate {κ Z Z' : C} (β : (κᘁ : C) ⊗ Z ⟶ Z') :
    nestCorner (pivotalCoevaluation Z) (η_ κ (κᘁ : C)) ≫ ((Zᘁ : C) ⊗ κ) ◁ β =
      pivotalCoevaluation Z' ≫ (βᘁ ≫ (turnedLoopIso κ Z).inv) ▷ Z' := by
  have hc : pivotalCoevaluation (κᘁ : C) ≫
      ((PivotalCategoryB.pivotalIso κ).inv ▷ (κᘁ : C)) = η_ κ (κᘁ : C) := by
    have h : pivotalCoevaluation (κᘁ : C) =
        η_ κ (κᘁ : C) ≫ (PivotalCategoryB.pivotalIso κ).hom ▷ (κᘁ : C) := by
      have hinv : (PivotalCategoryB.pivotalIso (κᘁ : C)).inv =
          ((PivotalCategoryB.pivotalIso κ).hom)ᘁ := by
        rw [← cancel_epi (PivotalCategoryB.pivotalIso (κᘁ : C)).hom, Iso.hom_inv_id,
          PivotalCategoryB.pivotalIso_rightDual_hom_comp]
      rw [pivotalCoevaluation, hinv, coevaluation_comp_rightAdjointMate]
    rw [h, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  rw [comp_whiskerRight, ← Category.assoc (pivotalCoevaluation Z'), pivotalCoevaluation_dinatural,
    Category.assoc, whisker_exchange, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [← hc]
  dsimp only [turnedLoopIso]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, comp_whiskerRight, ← Category.assoc,
    pivotalCoevaluation_comp_rightDualTensorIso]
  dsimp only [nestCorner, insertCorner]
  simp only [Category.assoc]
  monoidal

end ShortProofs.TuraevViroExtended
