import Canon.Other.Proofs.Category.FSIndicator
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The first Frobenius–Schur indicator

Rotation of a single tensor factor is trivial, so `ν_1(V)` is the dimension of `Hom(𝟙, V)`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

open PivotalCategory (pivotalIso)

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- The snake identity for the unit and its double dual. -/
theorem coevaluation_comp_unitDoubleDualIso :
    η_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ ≫ (unitRightDualIso C).hom ▷ ((𝟙_ C)ᘁ)ᘁ ≫ (λ_ _).hom ≫
      (unitDoubleDualIso (C := C)).hom = 𝟙 _ := by
  have hu : (unitDoubleDualIso (C := C)).hom =
      ((unitRightDualIso C).inv)ᘁ ≫ (unitRightDualIso C).hom := by
    simp [unitDoubleDualIso, rightDualMapIso]
  rw [hu, rightAdjointMate_state]
  calc
    _ = 𝟙 _ ⊗≫ η_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ ⊗≫
        ((unitRightDualIso C).hom ▷ (((𝟙_ C)ᘁ)ᘁ ⊗ 𝟙_ C) ≫
          𝟙_ C ◁ (((𝟙_ C)ᘁ)ᘁ ◁ (unitRightDualIso C).inv ≫ ε_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ)) ⊗≫
            𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ ▷ 𝟙_ C ≫
        ((𝟙_ C)ᘁ ⊗ ((𝟙_ C)ᘁ)ᘁ) ◁ (unitRightDualIso C).inv) ⊗≫
          (𝟙_ C)ᘁ ◁ ε_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ ⊗≫ (unitRightDualIso C).hom := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (unitRightDualIso C).inv ⊗≫
        (η_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ ▷ (𝟙_ C)ᘁ ⊗≫
          (𝟙_ C)ᘁ ◁ ε_ (𝟙_ C)ᘁ ((𝟙_ C)ᘁ)ᘁ) ⊗≫ (unitRightDualIso C).hom := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((unitRightDualIso C).inv ≫ (unitRightDualIso C).hom) ⊗≫ 𝟙 _ := by
      rw [evaluation_coevaluation'']; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

variable [PivotalCategory C]

/-- Rotating a single tensor factor does nothing. -/
theorem rotateHom_unit {V : C} (f : 𝟙_ C ⟶ V ⊗ 𝟙_ C) :
    rotateHom f = f ≫ (ρ_ V).hom ≫ (λ_ V).inv := by
  obtain ⟨g, rfl⟩ : ∃ g : 𝟙_ C ⟶ V, f = g ≫ (ρ_ V).inv :=
    ⟨f ≫ (ρ_ V).hom, by simp⟩
  have e : rotateHom (g ≫ (ρ_ V).inv) =
      (η_ Vᘁ (Vᘁ)ᘁ ≫ ((ρ_ Vᘁ).inv ≫ Vᘁ ◁ g ≫ ε_ V Vᘁ) ▷ (Vᘁ)ᘁ) ≫ (λ_ _).hom ≫
        (pivotalIso V).inv ≫ (λ_ V).inv := by
    simp only [rotateHom]
    monoidal
  rw [e, ← rightAdjointMate_state, comp_whiskerRight,
    ← Category.assoc (η_ Vᘁ (Vᘁ)ᘁ),
    ← coevaluation_comp_rightAdjointMate (rightAdjointMate g)]
  have hn : (gᘁ)ᘁ = (pivotalIso (𝟙_ C)).inv ≫ g ≫ (pivotalIso V).hom := by
    rw [PivotalCategory.pivotalIso_naturality, Iso.inv_hom_id_assoc]
  have hp : (pivotalIso (𝟙_ C)).inv = (unitDoubleDualIso (C := C)).hom := by
    rw [← Category.comp_id (pivotalIso (𝟙_ C)).inv, Iso.inv_comp_eq]
    exact pivotalIso_unit.symm
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, hn, hp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% coevaluation_comp_unitDoubleDualIso]
  simp

/-- Rotation is natural in the factors that are not moved. -/
theorem rotateHom_comp_whiskerLeft {V W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (h : W ⟶ W') :
    rotateHom (f ≫ V ◁ h) = rotateHom f ≫ h ▷ V := by
  calc
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ Vᘁ ◁ f ▷ (Vᘁ)ᘁ ⊗≫
        (((Vᘁ ⊗ V) ◁ h ≫ ε_ V Vᘁ ▷ W') ▷ (Vᘁ)ᘁ) ⊗≫ W' ◁ (pivotalIso V).inv := by
      simp only [rotateHom]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ Vᘁ ◁ f ▷ (Vᘁ)ᘁ ⊗≫
        ε_ V Vᘁ ▷ (W ⊗ (Vᘁ)ᘁ) ⊗≫ (h ▷ (Vᘁ)ᘁ ≫ W' ◁ (pivotalIso V).inv) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [rotateHom]; monoidal

/-- The rotation of a product of two states exchanges them. -/
theorem rotateHom_tensorHom {V W : C} (a : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ W) :
    rotateHom ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) = (λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ a) := by
  rw [tensorHom_def, ← Category.assoc, rotateHom_comp_whiskerLeft, rotateHom_unit,
    tensorHom_def', unitors_inv_equal]
  simp [unitors_equal]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The endomorphism `E^(1)_V` is the identity. -/
theorem fsEndo_one (V : C) : fsEndo k V 1 = LinearMap.id := by
  have aux : ∀ g : 𝟙_ C ⟶ V ⊗ 𝟙_ C, rotateHom g ≫ (λ_ V ≪≫ (ρ_ V).symm).hom = g :=
    fun g => by rw [rotateHom_unit]; simp
  exact LinearMap.ext fun f => aux f

/-- The first indicator is the dimension of the space of morphisms out of the unit. -/
theorem fsIndicator_one (V : C) [Module.Finite k (𝟙_ C ⟶ V)] :
    fsIndicator k V 1 = Module.finrank k (𝟙_ C ⟶ V) := by
  let e : (𝟙_ C ⟶ tensorPow V 1) ≃ₗ[k] (𝟙_ C ⟶ V) :=
    Linear.homCongr k (Iso.refl _) (ρ_ V)
  have : Module.Finite k (𝟙_ C ⟶ tensorPow V 1) := Module.Finite.equiv e.symm
  rw [fsIndicator, fsEndo_one, LinearMap.trace_id, e.finrank_eq]

end Canon
