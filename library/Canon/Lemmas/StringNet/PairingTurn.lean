import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.PairingSymmetry
import Canon.Lemmas.TensorCat.PivotalCyclic

/-!
# Turning two vertices keeps their pairing

In a spherical category two vertices with dual words of legs pair to the same scalar after both
are turned, one by a group of legs and the other by the dual group: the caps that were inside
are then outside, and pulling them over the sphere exchanges the left and the right trace.

## Main results

* `StringNet.nestCap_pairing_turnEquiv`: the invariance for two groups of legs in duality.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [PivotalCategoryB C] in
/-- A vertex with the legs `P ⊗ R` paired with one with the legs dual to them is that one with
the morphism `g : Pᘁ ⟶ R` and the evaluation of `R` applied. -/
theorem nestCap_pairing_coevaluation {P R : C} (χ : 𝟙_ C ⟶ (Rᘁ : C) ⊗ (Pᘁ : C))
    (g : (Pᘁ : C) ⟶ R) :
    (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ (η_ P (Pᘁ : C) ≫ P ◁ g)) ≫
        nestCap (ε_ P (Pᘁ : C)) (ε_ R (Rᘁ : C)) =
      χ ≫ (Rᘁ : C) ◁ g ≫ ε_ R (Rᘁ : C) := by
  rw [tensorHom_def, nestCap]
  calc
    _ = 𝟙 _ ⊗≫ χ ⊗≫ (Rᘁ : C) ◁ ((Pᘁ : C) ◁ η_ P (Pᘁ : C) ⊗≫
          (((Pᘁ : C) ⊗ P) ◁ g ≫ ε_ P (Pᘁ : C) ▷ R)) ⊗≫ ε_ R (Rᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ χ ⊗≫ (Rᘁ : C) ◁ (((Pᘁ : C) ◁ η_ P (Pᘁ : C) ⊗≫
          ε_ P (Pᘁ : C) ▷ (Pᘁ : C)) ⊗≫ g) ⊗≫ ε_ R (Rᘁ : C) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- A vertex that is the turn of `η ≫ P ◁ g` paired with the legs exchanged: the vertex `χ`
followed by the dual of `g` and the inverse pivotal isomorphism on the leg `Rᘁ`. -/
theorem nestCap_pairing_pivotalCoevaluation {P R : C} (χ : 𝟙_ C ⟶ (Pᘁ : C) ⊗ (Rᘁ : C))
    (g : (Pᘁ : C) ⟶ R) :
    (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ (pivotalCoevaluation P ≫ g ▷ P)) ≫
        nestCap (ε_ R (Rᘁ : C)) (ε_ P (Pᘁ : C)) =
      χ ≫ (Pᘁ : C) ◁ (gᘁ ≫ (pivotalIso P).inv) ≫ ε_ P (Pᘁ : C) := by
  rw [tensorHom_def, nestCap, pivotalCoevaluation]
  calc
    _ = 𝟙 _ ⊗≫ χ ⊗≫ (Pᘁ : C) ◁ ((Rᘁ : C) ◁ η_ (Pᘁ : C) ((Pᘁ : C)ᘁ : C) ⊗≫
          (((Rᘁ : C) ⊗ (Pᘁ : C)) ◁ (pivotalIso P).inv ≫
            ((Rᘁ : C) ◁ g ≫ ε_ R (Rᘁ : C)) ▷ P)) ⊗≫ ε_ P (Pᘁ : C) := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ χ ⊗≫ (Pᘁ : C) ◁ (((Rᘁ : C) ◁ η_ (Pᘁ : C) ((Pᘁ : C)ᘁ : C) ≫
          gᘁ ▷ ((Pᘁ : C) ⊗ ((Pᘁ : C)ᘁ : C))) ⊗≫ ε_ (Pᘁ : C) ((Pᘁ : C)ᘁ : C) ▷ ((Pᘁ : C)ᘁ : C) ⊗≫
            (pivotalIso P).inv) ⊗≫ ε_ P (Pᘁ : C) := by
      rw [← rightAdjointMate_comp_evaluation, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ χ ⊗≫ (Pᘁ : C) ◁ (gᘁ ⊗≫ (((Pᘁ : C)ᘁ : C) ◁ η_ (Pᘁ : C) ((Pᘁ : C)ᘁ : C) ⊗≫
          ε_ (Pᘁ : C) ((Pᘁ : C)ᘁ : C) ▷ ((Pᘁ : C)ᘁ : C)) ⊗≫ (pivotalIso P).inv) ⊗≫
            ε_ P (Pᘁ : C) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

variable [IsSpherical C]

/-- Turning both vertices keeps the pairing, for the evaluations of the chosen duals. -/
theorem nestCap_pairing_turnEquiv_rightDual {P R : C} (χ : 𝟙_ C ⟶ (Rᘁ : C) ⊗ (Pᘁ : C))
    (ψ : 𝟙_ C ⟶ P ⊗ R) :
    (λ_ (𝟙_ C)).inv ≫ (turnEquiv (Rᘁ : C) (Pᘁ : C) χ ⊗ₘ turnEquiv P R ψ) ≫
        nestCap (ε_ R (Rᘁ : C)) (ε_ P (Pᘁ : C)) =
      (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ nestCap (ε_ P (Pᘁ : C)) (ε_ R (Rᘁ : C)) := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Pᘁ : C)) ψ
  obtain ⟨g', rfl⟩ :=
    ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := ((Rᘁ : C)ᘁ : C)) χ
  rw [turnEquiv_coevaluation_comp, turnEquiv_coevaluation_comp,
    nestCap_pairing_pivotalCoevaluation, nestCap_pairing_coevaluation]
  let h : ((Rᘁ : C)ᘁ : C) ⟶ ((Rᘁ : C)ᘁ : C) := (g' ≫ g) ≫ (pivotalIso R).hom
  have hm : (gᘁ ≫ (pivotalIso P).inv)ᘁ = g ≫ (pivotalIso R).hom := by
    rw [← Iso.comp_inv_eq, rightAdjointMate_comp_pivotalIso_inv_rightAdjointMate]
  have hR : (pivotalCoevaluation (Rᘁ : C) ≫ g' ▷ (Rᘁ : C)) ≫
      (Pᘁ : C) ◁ (gᘁ ≫ (pivotalIso P).inv) ≫ ε_ P (Pᘁ : C) = rightTrace h := by
    rw [← rightAdjointMate_comp_evaluation, hm, rightTrace, comp_whiskerRight h,
      pivotalIso_rightDual_hom_eq, Category.assoc, Category.assoc,
      rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]
    simp only [h, pivotalCoevaluation, comp_whiskerRight, Category.assoc]
  have hL : (η_ (Rᘁ : C) ((Rᘁ : C)ᘁ : C) ≫ (Rᘁ : C) ◁ g') ≫ (Rᘁ : C) ◁ g ≫ ε_ R (Rᘁ : C) =
      leftTrace ((pivotalIso R).hom ≫ g' ≫ g) := by
    simp [leftTrace]
  rw [hR, hL, ← IsSpherical.leftTrace_eq_rightTrace,
    leftTrace_comp_comm (g' ≫ g) (pivotalIso R).hom]

/-- **Turning two vertices keeps their pairing.** For legs `P`, `R` in duality with `P'`, `R'`,
turning `ψ : 𝟙 ⟶ P ⊗ R` and `χ : 𝟙 ⟶ R' ⊗ P'` leaves the nested pairing as it was. -/
theorem nestCap_pairing_turnEquiv {P P' R R' : C} [ExactPairing P P'] [ExactPairing R R']
    (χ : 𝟙_ C ⟶ R' ⊗ P') (ψ : 𝟙_ C ⟶ P ⊗ R) :
    (λ_ (𝟙_ C)).inv ≫ (turnEquiv R' P' χ ⊗ₘ turnEquiv P R ψ) ≫
        nestCap (ε_ R R') (ε_ P P') =
      (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ ψ) ≫ nestCap (ε_ P P') (ε_ R R') := by
  have key : ∀ {X X' : C} [p : ExactPairing X X'],
      ∃ θ : X' ⟶ (Xᘁ : C), ε_ X X' = θ ▷ X ≫ ε_ X (Xᘁ : C) := fun {X X'} p =>
    ⟨(rightDualIso p HasRightDual.exact).hom,
      (Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation p HasRightDual.exact).symm⟩
  obtain ⟨p, hp⟩ := key (X := P) (X' := P')
  obtain ⟨r, hr⟩ := key (X := R) (X' := R')
  have hn : ∀ {A₁ A₂ B₁ B₂ : C} (b₁ : B₁ ⟶ (A₁ᘁ : C)) (b₂ : B₂ ⟶ (A₂ᘁ : C))
      (α : 𝟙_ C ⟶ B₂ ⊗ B₁) (β : 𝟙_ C ⟶ A₁ ⊗ A₂),
      (α ⊗ₘ β) ≫ nestCap (b₁ ▷ A₁ ≫ ε_ A₁ (A₁ᘁ : C)) (b₂ ▷ A₂ ≫ ε_ A₂ (A₂ᘁ : C)) =
        ((α ≫ (b₂ ⊗ₘ b₁)) ⊗ₘ β) ≫ nestCap (ε_ A₁ (A₁ᘁ : C)) (ε_ A₂ (A₂ᘁ : C)) := by
    intro A₁ A₂ B₁ B₂ b₁ b₂ α β
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_nestCap, id_tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hp, hr, hn, hn, ← turnEquiv_comp_tensorHom, nestCap_pairing_turnEquiv_rightDual]

end StringNet
