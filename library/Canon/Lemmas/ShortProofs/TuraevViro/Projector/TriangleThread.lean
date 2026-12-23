/-
A loop threaded through the three legs of a triangle at one corner.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StrandMaps
import Canon.Lemmas.StringNet.MergeDress

/-!
# A loop at one corner of a triangle

The vertex of a triangle with a loop coloured `κ` at the third of its corners and the unit loop at
the other two is the vertex with the coevaluation of `κ` inserted between its last two legs.

## Main definitions

* `ShortProofs.TuraevViroExtended.threeColours`: the colours of the corners.
* `ShortProofs.TuraevViroExtended.cornerInsertion`: the coevaluation inserted.

## Main results

* `ShortProofs.TuraevViroExtended.dressWord_threeColours`: the dressed vertex.
* `ShortProofs.TuraevViroExtended.vertex_comp_cornerInsertion`: a conjugated vector.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour `κ` at the place `2` and the unit object at the other places. -/
def threeColours (κ : C) : ℕ → C
  | 2 => κ
  | _ => 𝟙_ C

/-- The coevaluation of `κ` inserted between the second and the third of three legs. -/
def cornerInsertion (κ A₀ A₁ A₂ : C) :
    A₀ ⊗ (A₁ ⊗ (A₂ ⊗ 𝟙_ C)) ⟶ A₀ ⊗ ((A₁ ⊗ κ) ⊗ (((κᘁ : C) ⊗ A₂) ⊗ 𝟙_ C)) :=
  A₀ ◁ (A₁ ◁ insertCorner (η_ κ (κᘁ : C)) (A₂ ⊗ 𝟙_ C) ≫ (α_ _ _ _).inv ≫
    (A₁ ⊗ κ) ◁ (α_ _ _ _).inv)

/-- The threading of the coevaluation through three legs, with unit strands elsewhere. -/
theorem thread_cornerInsertion (κ : C) {A₀ A₁ A₂ B₀ B₁ B₂ : C}
    (c₀ : (𝟙_ C ⊗ A₀) ⊗ 𝟙_ C ⟶ B₀) (c₁ : (𝟙_ C ⊗ A₁) ⊗ κ ⟶ B₁)
    (c₂ : ((κᘁ : C) ⊗ A₂) ⊗ 𝟙_ C ⟶ B₂) (ψ : 𝟙_ C ⟶ A₀ ⊗ (A₁ ⊗ (A₂ ⊗ 𝟙_ C))) :
    ((λ_ (𝟙_ C)).inv ≫ ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ψ ≫
        threadStep (λ_ (𝟙_ C)).inv (threadStep (η_ κ (κᘁ : C))
          (threadStep (λ_ (𝟙_ C)).inv ((ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv)))) ▷ 𝟙_ C ≫
        (α_ _ _ _).hom ≫ _ ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ _).hom) ≫
          (c₀ ⊗ₘ (c₁ ⊗ₘ (c₂ ⊗ₘ 𝟙 (𝟙_ C)))) =
      ψ ≫ cornerInsertion κ A₀ A₁ A₂ ≫
        (((λ_ A₀).inv ≫ (ρ_ _).inv) ≫ c₀ ⊗ₘ
          ((λ_ A₁).inv ▷ κ ≫ c₁ ⊗ₘ ((ρ_ ((κᘁ : C) ⊗ A₂)).inv ≫ c₂ ⊗ₘ 𝟙 (𝟙_ C)))) := by
  have h : ((λ_ A₀).inv ≫ (ρ_ _).inv) ≫ c₀ ⊗ₘ
      ((λ_ A₁).inv ▷ κ ≫ c₁ ⊗ₘ ((ρ_ ((κᘁ : C) ⊗ A₂)).inv ≫ c₂ ⊗ₘ 𝟙 (𝟙_ C))) =
      (((λ_ A₀).inv ≫ (ρ_ _).inv) ⊗ₘ ((λ_ A₁).inv ▷ κ ⊗ₘ
        ((ρ_ ((κᘁ : C) ⊗ A₂)).inv ⊗ₘ 𝟙 (𝟙_ C)))) ≫ (c₀ ⊗ₘ (c₁ ⊗ₘ (c₂ ⊗ₘ 𝟙 (𝟙_ C)))) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp]
  rw [h, ← Category.assoc (cornerInsertion κ A₀ A₁ A₂), ← Category.assoc ψ]
  refine congrArg (· ≫ _) ?_
  dsimp only [cornerInsertion, threadStep, insertCorner]
  simp only [tensorHom_def]
  monoidal

/-- **A vector with the loop at the corner**: morphisms on the strands at the two sides of the
corner conjugate the vector, when one of them is the mate of a morphism at the head. -/
theorem vertex_comp_cornerInsertion {κ X X' Xd Xd' E A A' : C} (η : 𝟙_ C ⟶ X ⊗ Xd)
    (η' : 𝟙_ C ⟶ X' ⊗ Xd') (t : X ⟶ E ⊗ A) (inj : A ⊗ κ ⟶ A') (proj : X' ⟶ X ⊗ κ)
    (o : (κᘁ : C) ⊗ Xd ⟶ Xd')
    (h : nestCorner η (η_ κ (κᘁ : C)) ≫ (X ⊗ κ) ◁ o = η' ≫ proj ▷ Xd') :
    (η ≫ t ▷ Xd ≫ (α_ _ _ _).hom ≫ E ◁ A ◁ (ρ_ Xd).inv) ≫ cornerInsertion κ E A Xd ≫
        E ◁ (inj ⊗ₘ (o ⊗ₘ 𝟙 (𝟙_ C))) =
      η' ≫ (proj ≫ t ▷ κ ≫ (α_ _ _ _).hom ≫ E ◁ inj) ▷ Xd' ≫ (α_ _ _ _).hom ≫
        E ◁ A' ◁ (ρ_ Xd').inv := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% h]
  dsimp only [cornerInsertion, nestCorner, insertCorner]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  calc
    _ = η ⊗≫ (t ▷ Xd ≫ (E ⊗ A) ◁ ((λ_ Xd).inv ≫ η_ κ (κᘁ : C) ▷ Xd ≫ (α_ _ _ _).hom)) ⊗≫
        E ◁ (inj ▷ ((κᘁ : C) ⊗ Xd) ≫ A' ◁ o) ⊗≫ 𝟙 _ := by monoidal
    _ = η ⊗≫ (X ◁ ((λ_ Xd).inv ≫ η_ κ (κᘁ : C) ▷ Xd ≫ (α_ _ _ _).hom) ≫
          t ▷ (κ ⊗ ((κᘁ : C) ⊗ Xd))) ⊗≫
        E ◁ ((A ⊗ κ) ◁ o ≫ inj ▷ Xd') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]
    _ = η ⊗≫ X ◁ ((λ_ Xd).inv ≫ η_ κ (κᘁ : C) ▷ Xd ≫ (α_ _ _ _).hom) ⊗≫
        ((t ▷ κ ≫ (α_ _ _ _).hom) ▷ ((κᘁ : C) ⊗ Xd) ≫ (E ⊗ (A ⊗ κ)) ◁ o) ⊗≫
        (E ◁ inj) ▷ Xd' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

variable [PivotalCategoryB C]

/-- The strands of the threading without the duals of unit objects. -/
def threeStrand (κ : C) : ℕ → C
  | 2 => (κᘁ : C)
  | _ => 𝟙_ C

/-- The identification of a strand of the threading. -/
def threeStrandHom (κ : C) : ∀ m, ((threeColours κ m)ᘁ : C) ⟶ threeStrand κ m
  | 0 => (unitDualIso C).hom
  | 1 => (unitDualIso C).hom
  | 2 => 𝟙 _
  | _ + 3 => (unitDualIso C).hom

omit [PivotalCategoryB C] in
/-- The coevaluations of the threading. -/
theorem coevaluation_comp_threeStrandHom (κ : C) (m : ℕ) :
    η_ (threeColours κ (m + 1)) ((threeColours κ (m + 1))ᘁ : C) ≫
        (𝟙 _ ⊗ₘ threeStrandHom κ (m + 1)) =
      match m with
      | 1 => η_ κ (κᘁ : C)
      | 0 => (λ_ (𝟙_ C)).inv
      | _ + 2 => (λ_ (𝟙_ C)).inv := by
  rw [id_tensorHom]
  match m with
  | 0 => exact coevaluation_comp_unitDualIso_hom.trans unitors_inv_equal.symm
  | 1 =>
    exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  | m + 2 => exact coevaluation_comp_unitDualIso_hom.trans unitors_inv_equal.symm

/-- **The vertex with the loop at its third corner**, read through morphisms on its legs. -/
theorem dressWord_threeColours (κ : C) {A B : ℕ → C}
    (c : ∀ m, (((threeColours κ m)ᘁ : C) ⊗ A m) ⊗ threeColours κ (m + 1) ⟶ B m)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate Nat.succ 0 3)) :
    dressWord (P := fun m => ((threeColours κ m)ᘁ : C)) (S := fun m => threeColours κ (m + 1))
        Nat.succ (fun m => η_ (threeColours κ (m + 1)) _) 3 0 (pivotalCoevaluation (𝟙_ C))
        (ε_ (𝟙_ C) (unitDual C)) ψ ≫ listMap c (List.iterate Nat.succ 0 3) =
      ψ ≫ cornerInsertion κ (A 0) (A 1) (A 2) ≫
        (((endLoopIso (T := 𝟙_ C) (H := 𝟙_ C) rfl rfl (A 0)) ≪≫ ρ_ (A 0)).inv ≫ c 0 ⊗ₘ
          ((endLoopIso (H := 𝟙_ C) (T := κ) rfl rfl (A 1)).inv ≫ c 1 ⊗ₘ
            ((startLoopIso (H := κ) (T := 𝟙_ C) rfl rfl (A 2)).inv ≫ c 2 ⊗ₘ 𝟙 (𝟙_ C)))) := by
  have key := dressWord_natural_strand (A := A) (P := fun m => ((threeColours κ m)ᘁ : C))
    (S := fun m => threeColours κ (m + 1)) (P₂ := threeStrand κ)
    (S₂ := fun m => threeColours κ (m + 1)) Nat.succ (fun m => η_ (threeColours κ (m + 1)) _)
    (threeStrandHom κ) (fun m => 𝟙 (threeColours κ (m + 1))) 3 0 (𝟙 (𝟙_ C))
    (pivotalCoevaluation (𝟙_ C)) (ε_ (𝟙_ C) (unitDual C)) (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom
    (by
      rw [tensorHom_id]
      exact pivotalCoevaluation_unit.trans unitors_inv_equal.symm)
    (by
      rw [tensorHom_id, unitors_equal]
      exact unitDualIso_hom_whiskerRight_comp) ψ
  have hc : ∀ m, ∃ c' : (threeStrand κ m ⊗ A m) ⊗ threeColours κ (m + 1) ⟶ B m,
      c m = ((threeStrandHom κ m ▷ A m) ⊗ₘ 𝟙 _) ≫ c' := fun m => by
    have hiso : IsIso (threeStrandHom κ m) := by
      match m with
      | 0 | 1 | _ + 3 => exact Iso.isIso_hom (unitDualIso C)
      | 2 => exact IsIso.id _
    exact ⟨inv ((threeStrandHom κ m ▷ A m) ⊗ₘ 𝟙 _) ≫ c m, by rw [IsIso.hom_inv_id_assoc]⟩
  choose c' hc' using hc
  rw [listMap_congr (fun m _ => hc' m), listMap_comp, ← Category.assoc, key, funext (coevaluation_comp_threeStrandHom κ)]
  have e₀ : ((endLoopIso (T := 𝟙_ C) (H := 𝟙_ C) rfl rfl (A 0)) ≪≫ ρ_ (A 0)).inv ≫ c 0 =
      ((λ_ (A 0)).inv ≫ (ρ_ _).inv) ≫ c' 0 := by
    rw [hc' 0]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c' 0) ?_)
    show _ ≫ ((unitDualIso C).hom ▷ A 0 ⊗ₘ 𝟙 (𝟙_ C)) = _
    simp [endLoopIso, unitColourIso]
  have e₁ : (endLoopIso (H := 𝟙_ C) (T := κ) rfl rfl (A 1)).inv ≫ c 1 =
      (λ_ (A 1)).inv ▷ κ ≫ c' 1 := by
    rw [hc' 1]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c' 1) ?_)
    show _ ≫ ((unitDualIso C).hom ▷ A 1 ⊗ₘ 𝟙 κ) = _
    simp [endLoopIso, unitColourIso, ← comp_whiskerRight]
  have e₂ : (startLoopIso (H := κ) (T := 𝟙_ C) rfl rfl (A 2)).inv ≫ c 2 =
      (ρ_ ((κᘁ : C) ⊗ A 2)).inv ≫ c' 2 := by
    rw [hc' 2]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c' 2) ?_)
    show _ ≫ (𝟙 (κᘁ : C) ▷ A 2 ⊗ₘ 𝟙 (𝟙_ C)) = _
    simp [startLoopIso]
  rw [e₀, e₁, e₂]
  exact thread_cornerInsertion κ (c' 0) (c' 1) (c' 2) ψ

end ShortProofs.TuraevViroExtended
