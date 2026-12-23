import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.ExactPairing

/-!
# The dual of an object of the Drinfeld centre

If `C` is rigid, an object `(X, β)` of its centre has as dual `Xᘁ` with the half-braiding that is
the mate of `β⁻¹`. Its invertibility uses the left duals of `C`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace DrinfeldCenter

theorem halfBraiding_unit {X : C} (b : HalfBraiding X) :
    (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  obtain ⟨φ, hβ⟩ : ∃ φ : X ≅ X, (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ φ.hom ≫ (λ_ X).inv :=
    ⟨(ρ_ X).symm ≪≫ b.β (𝟙_ C) ≪≫ λ_ X, by simp⟩
  have h := b.naturality (λ_ (𝟙_ C)).hom
  rw [b.monoidal, hβ] at h
  have idem : φ.hom = φ.hom ≫ φ.hom := by
    calc φ.hom = 𝟙 _ ⊗≫ (X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X).hom ≫ φ.hom ≫ (λ_ X).inv) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [h]; monoidal
  have hone : φ.hom = 𝟙 X := by
    rw [← cancel_epi φ.hom]; simpa using idem.symm
  rw [hβ, hone, Category.id_comp]

variable [RightRigidCategory C]

/-- The component at `U` of the half-braiding of the dual of `X`: the mate of the inverse of the
component of `X`. -/
noncomputable def dualCrossing {X : C} (b : HalfBraiding X) (U : C) :
    (Xᘁ : C) ⊗ U ⟶ U ⊗ (Xᘁ : C) :=
  𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ (b.β U).inv ▷ (Xᘁ : C) ⊗≫
    ε_ X (Xᘁ : C) ▷ (U ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _

variable {X : C} (b : HalfBraiding X)

theorem dualCrossing_naturality {U V : C} (f : U ⟶ V) :
    (Xᘁ : C) ◁ f ≫ dualCrossing b V = dualCrossing b U ≫ f ▷ (Xᘁ : C) := by
  have h : f ▷ X ≫ (b.β V).inv = (b.β U).inv ≫ X ◁ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (b.naturality f).symm
  calc
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (f ▷ 𝟙_ C ≫ V ◁ η_ X (Xᘁ : C)) ⊗≫ (Xᘁ : C) ◁ (b.β V).inv ▷ (Xᘁ : C) ⊗≫
        ε_ X (Xᘁ : C) ▷ (V ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ X (Xᘁ : C) ⊗≫
        (Xᘁ : C) ◁ (f ▷ X ≫ (b.β V).inv) ▷ (Xᘁ : C) ⊗≫
        ε_ X (Xᘁ : C) ▷ (V ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ (b.β U).inv ▷ (Xᘁ : C) ⊗≫
        (((Xᘁ : C) ⊗ X) ◁ f ≫ ε_ X (Xᘁ : C) ▷ V) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by
      rw [whisker_exchange]; dsimp only [dualCrossing]; monoidal

theorem coevaluation_dualCrossing (U : C) :
    η_ X (Xᘁ : C) ▷ U ⊗≫ X ◁ dualCrossing b U =
      𝟙 _ ⊗≫ U ◁ η_ X (Xᘁ : C) ⊗≫ (b.β U).inv ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ (U ⊗ 𝟙_ C) ≫ (X ⊗ (Xᘁ : C)) ◁ U ◁ η_ X (Xᘁ : C)) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ (b.β U).inv ▷ (Xᘁ : C) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (U ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X (Xᘁ : C) ⊗≫
        (η_ X (Xᘁ : C) ▷ (U ⊗ X) ≫ (X ⊗ (Xᘁ : C)) ◁ (b.β U).inv) ▷ (Xᘁ : C) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (U ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X (Xᘁ : C) ⊗≫ (b.β U).inv ▷ (Xᘁ : C) ⊗≫
        (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ (U ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

theorem dualCrossing_evaluation (U : C) :
    dualCrossing b U ▷ X ⊗≫ U ◁ ε_ X (Xᘁ : C) =
      𝟙 _ ⊗≫ (Xᘁ : C) ◁ (b.β U).inv ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        ((Xᘁ : C) ◁ (b.β U).inv ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 U) ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        U ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        (((Xᘁ : C) ◁ (b.β U).inv ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 U) ▷ ((Xᘁ : C) ⊗ X) ≫
        U ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫
        ((Xᘁ : C) ◁ (b.β U).inv ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 U) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

theorem dualCrossing_tensor (U V : C) :
    dualCrossing b (U ⊗ V) = (α_ _ _ _).inv ≫ dualCrossing b U ▷ V ≫ (α_ _ _ _).hom ≫
      U ◁ dualCrossing b V ≫ (α_ _ _ _).inv := by
  have hi : (b.β (U ⊗ V)).inv =
      𝟙 _ ⊗≫ U ◁ (b.β V).inv ⊗≫ (b.β U).inv ▷ V ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (b.β (U ⊗ V)).hom, Iso.hom_inv_id, b.monoidal]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (b.β U).hom ▷ V ⊗≫ U ◁ ((b.β V).hom ≫ (b.β V).inv) ⊗≫
          (b.β U).inv ▷ V ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((b.β U).hom ≫ (b.β U).inv) ▷ V ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ X (Xᘁ : C) ▷ V ⊗≫
        (((Xᘁ : C) ◁ (b.β U).inv ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 U) ▷ ((Xᘁ : C) ⊗ V) ≫
        U ◁ dualCrossing b V) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ (η_ X (Xᘁ : C) ▷ V ⊗≫ X ◁ dualCrossing b V) ⊗≫
        ((Xᘁ : C) ◁ (b.β U).inv ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 U) ▷ (V ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_dualCrossing]; dsimp only [dualCrossing]; rw [hi]; monoidal

theorem dualCrossing_unit :
    dualCrossing b (𝟙_ C) = (ρ_ (Xᘁ : C)).hom ≫ (λ_ (Xᘁ : C)).inv := by
  have hi : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, halfBraiding_unit b]; simp
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossing]; rw [hi]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- The candidate inverse of `dualCrossing` at `U`, made with an exact pairing `(V, U)`. -/
noncomputable def dualCrossingInv (V U : C) [ExactPairing V U] : U ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ U :=
  𝟙 _ ⊗≫ (U ⊗ (Xᘁ : C)) ◁ η_ V U ⊗≫ U ◁ dualCrossing b V ▷ U ⊗≫
    ε_ V U ▷ ((Xᘁ : C) ⊗ U) ⊗≫ 𝟙 _

theorem dualCrossing_comp_inv (V U : C) [ExactPairing V U] :
    dualCrossing b U ≫ dualCrossingInv b V U = 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (dualCrossing b U ▷ 𝟙_ C ≫ (U ⊗ (Xᘁ : C)) ◁ η_ V U) ⊗≫
        U ◁ dualCrossing b V ▷ U ⊗≫ ε_ V U ▷ ((Xᘁ : C) ⊗ U) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossingInv]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ U) ◁ η_ V U ⊗≫
        (((α_ _ _ _).inv ≫ dualCrossing b U ▷ V ≫ (α_ _ _ _).hom ≫
          U ◁ dualCrossing b V ≫ (α_ _ _ _).inv) ≫ ε_ V U ▷ (Xᘁ : C)) ▷ U ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (U ◁ η_ V U ⊗≫ ε_ V U ▷ U) ⊗≫ 𝟙 _ := by
      rw [← dualCrossing_tensor, ← dualCrossing_naturality, dualCrossing_unit]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

theorem dualCrossingInv_comp (V U : C) [ExactPairing V U] :
    dualCrossingInv b V U ≫ dualCrossing b U = 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (U ⊗ (Xᘁ : C)) ◁ η_ V U ⊗≫ U ◁ dualCrossing b V ▷ U ⊗≫
        (ε_ V U ▷ ((Xᘁ : C) ⊗ U) ≫ 𝟙_ C ◁ dualCrossing b U) ⊗≫ 𝟙 _ := by
      dsimp only [dualCrossingInv]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((Xᘁ : C) ◁ η_ V U ≫ ((α_ _ _ _).inv ≫
          dualCrossing b V ▷ U ≫ (α_ _ _ _).hom ≫ V ◁ dualCrossing b U ≫
          (α_ _ _ _).inv)) ⊗≫ ε_ V U ▷ (U ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ η_ V U ⊗≫ ε_ V U ▷ U) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← dualCrossing_tensor, dualCrossing_naturality, dualCrossing_unit]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

variable [LeftRigidCategory C]

/-- The half-braiding of the dual of an object of the centre. -/
noncomputable def dualHalfBraiding : HalfBraiding (Xᘁ : C) where
  β U := ⟨dualCrossing b U, dualCrossingInv b (ᘁU : C) U, dualCrossing_comp_inv b (ᘁU : C) U,
    dualCrossingInv_comp b (ᘁU : C) U⟩
  monoidal := dualCrossing_tensor b
  naturality := dualCrossing_naturality b

omit [LeftRigidCategory C] in
theorem coevaluation_comm (U : C) :
    η_ X (Xᘁ : C) ▷ U ≫ (α_ _ _ _).hom ≫ X ◁ dualCrossing b U ≫ (α_ _ _ _).inv ≫
        (b.β U).hom ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X (Xᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ U ⊗≫ X ◁ dualCrossing b U) ⊗≫
        (b.β U).hom ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X (Xᘁ : C) ⊗≫ ((b.β U).inv ≫ (b.β U).hom) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [coevaluation_dualCrossing]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [LeftRigidCategory C] in
theorem evaluation_comm (U : C) :
    ε_ X (Xᘁ : C) ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ _ _ _).hom ≫ (Xᘁ : C) ◁ (b.β U).hom ≫ (α_ _ _ _).inv ≫
        dualCrossing b U ▷ X ≫ (α_ _ _ _).hom) ≫ U ◁ ε_ X (Xᘁ : C) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (b.β U).hom ⊗≫
        (dualCrossing b U ▷ X ⊗≫ U ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((b.β U).hom ≫ (b.β U).inv) ⊗≫ ε_ X (Xᘁ : C) ▷ U ⊗≫ 𝟙 _ := by
      rw [dualCrossing_evaluation]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The dual in `C` of an object of the centre, with the mate of the inverse half-braiding. It is
the right dual of the rigid structure of the centre. -/
noncomputable def dualObj (X : DrinfeldCenter C) : DrinfeldCenter C :=
  ⟨(X.1)ᘁ, dualHalfBraiding X.2⟩

end DrinfeldCenter

end Canon
