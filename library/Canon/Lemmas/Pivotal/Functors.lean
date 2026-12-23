/-
Pivotal functors and the second evaluations of exact pairings.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.CategoryTheory.PivotalFunctor

/-!
# Pivotal functors and exact pairings

In a pivotal category each exact pairing of `P` with `Y` has a second evaluation `P ⊗ Y ⟶ 𝟙`,
`CategoryTheory.PivotalWord.fe`.  A pivotal functor respects the second evaluations of all exact
pairings.  If a monoidal functor respects those of two exact pairings, then also that of their
tensor product.

## Main results

* `CategoryTheory.tensorHom_comp_fe`: morphisms that respect the evaluations of two exact pairings
  respect their second evaluations.
* `CategoryTheory.Functor.IsPivotal.fe_map`: pivotal functors respect second evaluations.
* `CategoryTheory.Functor.fe_map_tensor`: tensor products of exact pairings.
* `CategoryTheory.Functor.isPivotal_of_fe_map`: one exact pairing for each object is enough.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory PivotalCategory PivotalUnit PivotalWord
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A nested pairing, written out. -/
theorem nested_pairing_eq {X₁ X₂ Y₁ Y₂ : C} (e₁ : X₁ ⊗ Y₁ ⟶ 𝟙_ C) (e₂ : X₂ ⊗ Y₂ ⟶ 𝟙_ C) :
    (𝟙 ((X₁ ⊗ X₂) ⊗ Y₂ ⊗ Y₁) ⊗≫ X₁ ◁ (e₂ ▷ Y₁) ⊗≫ e₁ : _ ⟶ 𝟙_ C) =
      (α_ X₁ X₂ (Y₂ ⊗ Y₁)).hom ≫ X₁ ◁ (α_ X₂ Y₂ Y₁).inv ≫ X₁ ◁ e₂ ▷ Y₁ ≫ X₁ ◁ (λ_ Y₁).hom ≫ e₁ := by
  monoidal

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries a nested pairing to the nested pairing of the images. -/
theorem Functor.map_nested_pairing (X₁ X₂ Y₁ Y₂ : C) (e₁ : X₁ ⊗ Y₁ ⟶ 𝟙_ C)
    (e₂ : X₂ ⊗ Y₂ ⟶ 𝟙_ C) :
    μ F (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ F.map ((α_ X₁ X₂ (Y₂ ⊗ Y₁)).hom ≫ X₁ ◁ (α_ X₂ Y₂ Y₁).inv ≫
        X₁ ◁ e₂ ▷ Y₁ ≫ X₁ ◁ (λ_ Y₁).hom ≫ e₁) ≫ η F =
      (δ F X₁ X₂ ⊗ₘ δ F Y₂ Y₁) ≫ (α_ (F.obj X₁) (F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁)).hom ≫
        F.obj X₁ ◁ (α_ (F.obj X₂) (F.obj Y₂) (F.obj Y₁)).inv ≫
        F.obj X₁ ◁ (μ F X₂ Y₂ ≫ F.map e₂ ≫ η F) ▷ F.obj Y₁ ≫ F.obj X₁ ◁ (λ_ (F.obj Y₁)).hom ≫
        μ F X₁ Y₁ ≫ F.map e₁ ≫ η F := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, associator_naturality_right_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]

/-- A monoidal functor carries the evaluation of a tensor product of exact pairings to that of the
tensor product of the images. -/
theorem Functor.map_tensor_evaluation (X₁ X₂ Y₁ Y₂ : C) [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] :
    letI := F.mapExactPairing X₁ Y₁
    letI := F.mapExactPairing X₂ Y₂
    μ F (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ≫ F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫ η F =
      (δ F Y₂ Y₁ ⊗ₘ δ F X₁ X₂) ≫ ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) := by
  let _ := F.mapExactPairing X₁ Y₁
  let _ := F.mapExactPairing X₂ Y₂
  rw [ExactPairing.tensor_evaluation_eq, ExactPairing.tensor_evaluation_eq]
  exact F.map_nested_pairing Y₂ Y₁ X₂ X₁ (ε_ X₂ Y₂) (ε_ X₁ Y₁)

end Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- Morphisms that respect the evaluations of two exact pairings respect their second evaluations.
-/
theorem tensorHom_comp_fe {P Q Y Z : C} (p : ExactPairing P Y) (q : ExactPairing Q Z) (a : P ⟶ Q)
    (b : Y ⟶ Z) (h : (b ⊗ₘ a) ≫ ε_ Q Z = ε_ P Y) : (a ⊗ₘ b) ≫ fe q = fe p := by
  have e : (leftDualIso p (inferInstance : ExactPairing (ᘁY : C) Y)).hom =
      a ≫ (leftDualIso q (inferInstance : ExactPairing (ᘁZ : C) Z)).hom ≫ (ᘁb) := by
    apply leftDualIso_hom_eq
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_leftDualIso_ev, ← h,
      MonoidalCategory.tensorHom_def', Category.assoc]
  rw [fe, fe, e, comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← pe_dinat,
    ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def, Category.assoc]

/-- The second evaluation of the chosen left dual. -/
theorem fe_leftDual (Y : C) : fe (inferInstance : ExactPairing (ᘁY : C) Y) = pe Y := by
  rw [fe, leftDualIso_hom_eq _ _ (𝟙 _) (by simp), id_whiskerRight, Category.id_comp]

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [LeftRigidCategory D]
  [PivotalCategory D]

/-- A pivotal functor respects the second evaluation of every exact pairing. -/
theorem Functor.IsPivotal.fe_map {F : C ⥤ D} [F.Monoidal] (hF : F.IsPivotal) {P Y : C}
    (p : ExactPairing P Y) :
    fe (F.mapExactPairing P Y) = μ F P Y ≫ F.map (fe p) ≫ η F := by
  have h₁ := (F.isPivotal_iff_evaluation).mp hF Y
  have h₂ := whisker_leftDualIso_ev p (inferInstance : ExactPairing (ᘁY : C) Y)
  have h₃ := tensorHom_comp_fe (F.mapExactPairing P Y) (F.mapExactPairing (ᘁY : C) Y)
    (F.map (leftDualIso p (inferInstance : ExactPairing (ᘁY : C) Y)).hom) (𝟙 _) (by
      rw [id_tensorHom]
      change _ ≫ μ F Y (ᘁY : C) ≫ F.map (ε_ (ᘁY : C) Y) ≫ η F =
        μ F Y P ≫ F.map (ε_ P Y) ≫ η F
      rw [μ_natural_right_assoc, ← F.map_comp_assoc, h₂])
  rw [← h₃, tensorHom_id]
  refine (congrArg _ h₁).trans ?_
  rw [μ_natural_left_assoc, ← F.map_comp_assoc]
  rfl

variable (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor is pivotal if it respects the second evaluation of one exact pairing for
each object. -/
theorem Functor.isPivotal_of_fe_map (h : ∀ Y : C, ∃ (P : C) (p : ExactPairing P Y),
    fe (F.mapExactPairing P Y) = μ F P Y ≫ F.map (fe p) ≫ η F) : F.IsPivotal := by
  refine F.isPivotal_iff_evaluation.2 fun Y => ?_
  obtain ⟨P, p, hp⟩ := h Y
  have h₁ := whisker_leftDualIso_ev (inferInstance : ExactPairing (ᘁY : C) Y) p
  generalize (leftDualIso (inferInstance : ExactPairing (ᘁY : C) Y) p).hom = a at h₁
  have h₂ := tensorHom_comp_fe (inferInstance : ExactPairing (ᘁY : C) Y) p a (𝟙 Y)
    (by rwa [id_tensorHom])
  have h₃ := tensorHom_comp_fe (F.mapExactPairing (ᘁY : C) Y) (F.mapExactPairing P Y) (F.map a)
    (𝟙 _) (by
      rw [id_tensorHom]
      change _ ≫ μ F Y P ≫ F.map (ε_ P Y) ≫ η F = μ F Y (ᘁY : C) ≫ F.map (ε_ (ᘁY : C) Y) ≫ η F
      rw [μ_natural_right_assoc, ← F.map_comp_assoc, h₁])
  rw [tensorHom_id] at h₂ h₃
  refine h₃.symm.trans ?_
  rw [hp, μ_natural_left_assoc, ← F.map_comp_assoc, h₂, fe_leftDual]
  rfl

/-- A monoidal functor respects the second evaluation of the unit. -/
theorem Functor.fe_map_unit :
    fe (F.mapExactPairing (𝟙_ C) (𝟙_ C)) =
      μ F _ _ ≫ F.map (fe (exactPairingUnit (C := C))) ≫ η F := by
  have h : (η F ⊗ₘ η F) ≫ (ρ_ (𝟙_ D)).hom =
      μ F (𝟙_ C) (𝟙_ C) ≫ F.map (ρ_ (𝟙_ C)).hom ≫ η F := by
    rw [Functor.Monoidal.map_rightUnitor, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      rightUnitor_naturality]
  rw [← tensorHom_comp_fe (F.mapExactPairing (𝟙_ C) (𝟙_ C)) (exactPairingUnit (C := D)) (η F)
    (η F) h, fe_unit, fe_unit, h]

/-- If a monoidal functor respects the second evaluations of two exact pairings, then also that of
their tensor product. -/
theorem Functor.fe_map_tensor {X₁ X₂ Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂)
    (h₁ : fe (F.mapExactPairing X₁ Y₁) = μ F X₁ Y₁ ≫ F.map (fe p₁) ≫ η F)
    (h₂ : fe (F.mapExactPairing X₂ Y₂) = μ F X₂ Y₂ ≫ F.map (fe p₂) ≫ η F) :
    fe (F.mapExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) = μ F (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫
      F.map (fe (inferInstance : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁))) ≫ η F := by
  let _ := F.mapExactPairing X₁ Y₁
  let _ := F.mapExactPairing X₂ Y₂
  rw [← tensorHom_comp_fe (F.mapExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁))
    (inferInstance : ExactPairing (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁)) (δ F X₁ X₂)
    (δ F Y₂ Y₁) (F.map_tensor_evaluation X₁ X₂ Y₁ Y₂).symm, fe_tensor, fe_tensor,
    nested_pairing_eq, nested_pairing_eq, h₁, h₂]
  exact (F.map_nested_pairing X₁ X₂ Y₁ Y₂ (fe p₁) (fe p₂)).symm

end CategoryTheory
