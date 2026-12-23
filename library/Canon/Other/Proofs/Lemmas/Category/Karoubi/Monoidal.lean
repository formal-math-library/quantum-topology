import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The idempotent completion of a monoidal category

The tensor product of `(X, p)` and `(Y, q)` is `(X ⊗ Y, p ⊗ q)`.
-/

noncomputable section

universe v u

namespace Canon

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The monoidal structure on the idempotent completion of a monoidal category. -/
abbrev karoubiMonoidalStruct : MonoidalCategoryStruct (Karoubi C) where
  tensorObj P Q := ⟨P.X ⊗ Q.X, P.p ⊗ₘ Q.p, by simp⟩
  whiskerLeft P _ _ f := ⟨P.p ⊗ₘ f.f, by simp⟩
  whiskerRight f Q := ⟨f.f ⊗ₘ Q.p, by simp⟩
  tensorHom f g := ⟨f.f ⊗ₘ g.f, by simp⟩
  tensorUnit := ⟨𝟙_ C, 𝟙 _, by simp⟩
  associator P Q S :=
    { hom := ⟨((P.p ⊗ₘ Q.p) ⊗ₘ S.p) ≫ (α_ P.X Q.X S.X).hom, by simp⟩
      inv := ⟨(P.p ⊗ₘ (Q.p ⊗ₘ S.p)) ≫ (α_ P.X Q.X S.X).inv, by simp⟩
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp }
  leftUnitor P :=
    { hom := ⟨(λ_ P.X).hom ≫ P.p, by simp⟩
      inv := ⟨P.p ≫ (λ_ P.X).inv, by simp⟩
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp }
  rightUnitor P :=
    { hom := ⟨(ρ_ P.X).hom ≫ P.p, by simp⟩
      inv := ⟨P.p ≫ (ρ_ P.X).inv, by simp⟩
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp }

/-- The idempotent completion of a monoidal category is monoidal. -/
abbrev karoubiMonoidal : MonoidalCategory (Karoubi C) :=
  letI := karoubiMonoidalStruct C
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => by ext; rfl)
    (id_tensorHom := fun _ _ _ _ => by ext; rfl)
    (tensorHom_id := fun _ _ => by ext; rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Karoubi.hom_ext _ _ <| by
      change (f₁.f ⊗ₘ f₂.f) ≫ (g₁.f ⊗ₘ g₂.f) = (f₁.f ≫ g₁.f) ⊗ₘ (f₂.f ≫ g₂.f)
      simp)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => Karoubi.hom_ext _ _ <| by
      change ((f₁.f ⊗ₘ f₂.f) ⊗ₘ f₃.f) ≫ ((Y₁.p ⊗ₘ Y₂.p) ⊗ₘ Y₃.p) ≫ (α_ _ _ _).hom =
        (((X₁.p ⊗ₘ X₂.p) ⊗ₘ X₃.p) ≫ (α_ _ _ _).hom) ≫ (f₁.f ⊗ₘ f₂.f ⊗ₘ f₃.f)
      simp)
    (leftUnitor_naturality := fun {X Y} f => Karoubi.hom_ext _ _ <| by
      change (𝟙 (𝟙_ C) ⊗ₘ f.f) ≫ (λ_ Y.X).hom ≫ Y.p = ((λ_ X.X).hom ≫ X.p) ≫ f.f
      simp)
    (rightUnitor_naturality := fun {X Y} f => Karoubi.hom_ext _ _ <| by
      change (f.f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y.X).hom ≫ Y.p = ((ρ_ X.X).hom ≫ X.p) ≫ f.f
      simp)
    (pentagon := fun W X Y Z => Karoubi.hom_ext _ _ <| by
      change ((((W.p ⊗ₘ X.p) ⊗ₘ Y.p) ≫ (α_ _ _ _).hom) ⊗ₘ Z.p) ≫
          (((W.p ⊗ₘ (X.p ⊗ₘ Y.p)) ⊗ₘ Z.p) ≫ (α_ _ _ _).hom) ≫
            (W.p ⊗ₘ ((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ _ _ _).hom) =
        ((((W.p ⊗ₘ X.p) ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ _ _ _).hom) ≫
          ((W.p ⊗ₘ X.p) ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ (α_ _ _ _).hom
      have h₁ := tensorHom_comp_tensorHom ((W.p ⊗ₘ X.p) ⊗ₘ Y.p) Z.p (α_ W.X X.X Y.X).hom (𝟙 Z.X)
      have h₂ := tensorHom_comp_tensorHom W.p ((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) (𝟙 W.X) (α_ X.X Y.X Z.X).hom
      simp only [Category.comp_id, tensorHom_id, id_tensorHom] at h₁ h₂
      have h₃ : (α_ W.X X.X Y.X).hom ▷ Z.X ≫ ((W.p ⊗ₘ (X.p ⊗ₘ Y.p)) ⊗ₘ Z.p) =
          (((W.p ⊗ₘ X.p) ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ W.X X.X Y.X).hom ▷ Z.X := by
        rw [h₁, ← tensorHom_id, tensorHom_comp_tensorHom, associator_naturality, Category.id_comp]
      rw [← h₁, ← h₂]
      simp only [Category.assoc]
      rw [← associator_naturality_assoc W.p (X.p ⊗ₘ Y.p) Z.p]
      simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Karoubi.idem]
      rw [reassoc_of% h₃, pentagon, ← associator_naturality_assoc (W.p ⊗ₘ X.p) Y.p Z.p])
    (triangle := fun X Y => Karoubi.hom_ext _ _ <| by
      change (((X.p ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ Y.p) ≫ (α_ _ _ _).hom) ≫
          (X.p ⊗ₘ (λ_ Y.X).hom ≫ Y.p) = ((ρ_ X.X).hom ≫ X.p) ⊗ₘ Y.p
      rw [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom]
      simp [tensorHom_def])

end Canon
