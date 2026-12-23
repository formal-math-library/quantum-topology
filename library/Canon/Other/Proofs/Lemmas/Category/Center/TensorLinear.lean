import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Tensoring is linear over a category mapping to the centre

Let `R : B ⥤ C` be monoidal. Tensoring on the left is linear for the right action of `B` through
`R`, and tensoring on the right for the left action. If `R` lifts to the Drinfeld centre, tensoring
on the other side is linear too, by the half-braidings.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

section

variable (R : B ⥤ C) [R.Monoidal]

/-- Tensoring on the left is linear for the right action through a monoidal functor, by the
associator. -/
@[instance_reducible]
def tensorLeftRightLinearAlong (c : C) :
    letI := restrictRightAction R C
    (tensorLeft c).RightLinear B :=
  letI := restrictRightAction R C
  rightLinearOfIso (fun m a ↦ α_ c m (R.obj a))
    (fun m _ _ g ↦ (associator_naturality_right c m (R.map g)))
    (fun f a ↦ associator_naturality_middle c f (R.obj a))
    (fun m a a' ↦ by
      change (α_ c m (R.obj (a ⊗ a'))).hom ≫
          c ◁ (m ◁ δ R a a' ≫ (α_ m (R.obj a) (R.obj a')).inv) =
        ((c ⊗ m) ◁ δ R a a' ≫ (α_ (c ⊗ m) (R.obj a) (R.obj a')).inv) ≫
          (α_ c m (R.obj a)).hom ▷ R.obj a' ≫ (α_ c (m ⊗ R.obj a) (R.obj a')).hom
      simp)
    (fun m ↦ by
      change (c ⊗ m) ◁ η R ≫ (ρ_ (c ⊗ m)).hom =
        (α_ c m (R.obj (𝟙_ B))).hom ≫ c ◁ (m ◁ η R ≫ (ρ_ m).hom)
      simp)

/-- Tensoring on the right is linear for the left action through a monoidal functor, by the
associator. -/
@[instance_reducible]
def tensorRightLeftLinearAlong (d : C) :
    letI := restrictLeftAction R C
    (tensorRight d).LeftLinear B :=
  letI := restrictLeftAction R C
  leftLinearOfIso (fun a m ↦ (α_ (R.obj a) m d).symm)
    (fun g m ↦ (associator_inv_naturality_left (R.map g) m d))
    (fun a _ _ f ↦ associator_inv_naturality_middle (R.obj a) f d)
    (fun a a' m ↦ by
      change (α_ (R.obj (a ⊗ a')) m d).inv ≫
          (δ R a a' ▷ m ≫ (α_ (R.obj a) (R.obj a') m).hom) ▷ d =
        (δ R a a' ▷ (m ⊗ d) ≫ (α_ (R.obj a) (R.obj a') (m ⊗ d)).hom) ≫
          R.obj a ◁ (α_ (R.obj a') m d).inv ≫ (α_ (R.obj a) (R.obj a' ⊗ m) d).inv
      simp)
    (fun m ↦ by
      change η R ▷ (m ⊗ d) ≫ (λ_ (m ⊗ d)).hom =
        (α_ (R.obj (𝟙_ B)) m d).inv ≫ (η R ▷ m ≫ (λ_ m).hom) ▷ d
      simp)

end

section

variable {c m : C} {X X₁ X₂ : C} {β : X ⊗ c ≅ c ⊗ X} {β₁ : X₁ ⊗ c ≅ c ⊗ X₁}
  {β₂ : X₂ ⊗ c ≅ c ⊗ X₂}

/-- Crossing backwards past a composite object is crossing backwards past its factors. -/
private theorem crossBack_tensor {d : X ⟶ X₁ ⊗ X₂}
    (h : d ▷ c ≫ (α_ X₁ X₂ c).hom ≫ X₁ ◁ β₂.hom ≫ (α_ X₁ c X₂).inv ≫
      β₁.hom ▷ X₂ ≫ (α_ c X₁ X₂).hom = β.hom ≫ c ◁ d) :
    ((α_ m c X).hom ≫ m ◁ β.inv ≫ (α_ m X c).inv) ≫ (m ◁ d ≫ (α_ m X₁ X₂).inv) ▷ c =
      ((m ⊗ c) ◁ d ≫ (α_ (m ⊗ c) X₁ X₂).inv) ≫
        ((α_ m c X₁).hom ≫ m ◁ β₁.inv ≫ (α_ m X₁ c).inv) ▷ X₂ ≫
          (α_ (m ⊗ X₁) c X₂).hom ≫ (m ⊗ X₁) ◁ β₂.inv ≫ (α_ (m ⊗ X₁) X₂ c).inv := by
  have h' : β.inv ≫ d ▷ c = c ◁ d ≫ (α_ c X₁ X₂).inv ≫ β₁.inv ▷ X₂ ≫ (α_ X₁ c X₂).hom ≫
      X₁ ◁ β₂.inv ≫ (α_ X₁ X₂ c).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  calc _ = 𝟙 _ ⊗≫ m ◁ (β.inv ≫ d ▷ c) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h']; monoidal

/-- Crossing backwards past an object mapping to the unit is the unitors. -/
private theorem crossBack_unit {e : X ⟶ 𝟙_ C}
    (h : e ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv = β.hom ≫ c ◁ e) :
    (m ⊗ c) ◁ e ≫ (ρ_ (m ⊗ c)).hom =
      ((α_ m c X).hom ≫ m ◁ β.inv ≫ (α_ m X c).inv) ≫ (m ◁ e ≫ (ρ_ m).hom) ▷ c := by
  have h' : β.inv ≫ e ▷ c = c ◁ e ≫ (ρ_ c).hom ≫ (λ_ c).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  calc _ = 𝟙 _ ⊗≫ m ◁ (c ◁ e ≫ (ρ_ c).hom ≫ (λ_ c).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h']; monoidal

/-- Crossing past a composite object is crossing past its factors. -/
private theorem cross_tensor {d : X ⟶ X₁ ⊗ X₂}
    (h : d ▷ c ≫ (α_ X₁ X₂ c).hom ≫ X₁ ◁ β₂.hom ≫ (α_ X₁ c X₂).inv ≫
      β₁.hom ▷ X₂ ≫ (α_ c X₁ X₂).hom = β.hom ≫ c ◁ d) :
    ((α_ X c m).inv ≫ β.hom ▷ m ≫ (α_ c X m).hom) ≫ c ◁ (d ▷ m ≫ (α_ X₁ X₂ m).hom) =
      (d ▷ (c ⊗ m) ≫ (α_ X₁ X₂ (c ⊗ m)).hom) ≫
        X₁ ◁ ((α_ X₂ c m).inv ≫ β₂.hom ▷ m ≫ (α_ c X₂ m).hom) ≫
          (α_ X₁ c _).inv ≫ β₁.hom ▷ (X₂ ⊗ m) ≫ (α_ c X₁ _).hom := by
  calc _ = 𝟙 _ ⊗≫ (β.hom ≫ c ◁ d) ▷ m ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- Crossing past an object mapping to the unit is the unitors. -/
private theorem cross_unit {e : X ⟶ 𝟙_ C}
    (h : e ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv = β.hom ≫ c ◁ e) :
    e ▷ (c ⊗ m) ≫ (λ_ (c ⊗ m)).hom =
      ((α_ X c m).inv ≫ β.hom ▷ m ≫ (α_ c X m).hom) ≫ c ◁ (e ▷ m ≫ (λ_ m).hom) := by
  calc _ = 𝟙 _ ⊗≫ (e ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv) ▷ m ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- Crossing backwards is natural in the object crossed over. -/
private theorem crossBack_natural {g : X₁ ⟶ X₂} (h : g ▷ c ≫ β₂.hom = β₁.hom ≫ c ◁ g) :
    (m ⊗ c) ◁ g ≫ (α_ m c X₂).hom ≫ m ◁ β₂.inv ≫ (α_ m X₂ c).inv =
      ((α_ m c X₁).hom ≫ m ◁ β₁.inv ≫ (α_ m X₁ c).inv) ≫ (m ◁ g) ▷ c := by
  have h' : c ◁ g ≫ β₂.inv = β₁.inv ≫ g ▷ c := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h',
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle, Category.assoc,
    Category.assoc]

/-- Crossing backwards is natural in the object moved. -/
private theorem crossBack_natural_moved {m' : C} (f : m ⟶ m') :
    (f ▷ c) ▷ X₁ ≫ (α_ m' c X₁).hom ≫ m' ◁ β₁.inv ≫ (α_ m' X₁ c).inv =
      ((α_ m c X₁).hom ≫ m ◁ β₁.inv ≫ (α_ m X₁ c).inv) ≫ (f ▷ X₁) ▷ c := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp

/-- Crossing is natural in the object crossing. -/
private theorem cross_natural {g : X₁ ⟶ X₂} (h : g ▷ c ≫ β₂.hom = β₁.hom ≫ c ◁ g) :
    g ▷ (c ⊗ m) ≫ (α_ X₂ c m).inv ≫ β₂.hom ▷ m ≫ (α_ c X₂ m).hom =
      ((α_ X₁ c m).inv ≫ β₁.hom ▷ m ≫ (α_ c X₁ m).hom) ≫ c ◁ (g ▷ m) := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp

/-- Crossing is natural in the object moved along. -/
private theorem cross_natural_moved {m' : C} (f : m ⟶ m') :
    X₁ ◁ (c ◁ f) ≫ (α_ X₁ c m').inv ≫ β₁.hom ▷ m' ≫ (α_ c X₁ m').hom =
      ((α_ X₁ c m).inv ≫ β₁.hom ▷ m ≫ (α_ c X₁ m).hom) ≫ c ◁ (X₁ ◁ f) := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

end

variable (Z : B ⥤ DrinfeldCenter C) [Z.Monoidal]

/-- The crossing past an object of the image of a tensor product is the composite crossing. -/
theorem crossing_map_tensor (a a' : B) (c : C) :
    δ (Z ⋙ DrinfeldCenter.forget C) a a' ▷ c ≫ (α_ (Z.obj a).1 (Z.obj a').1 c).hom ≫
        (Z.obj a).1 ◁ ((Z.obj a').2.β c).hom ≫ (α_ (Z.obj a).1 c (Z.obj a').1).inv ≫
          ((Z.obj a).2.β c).hom ▷ (Z.obj a').1 ≫ (α_ c (Z.obj a).1 (Z.obj a').1).hom =
      ((Z.obj (a ⊗ a')).2.β c).hom ≫ c ◁ δ (Z ⋙ DrinfeldCenter.forget C) a a' := by
  have e : δ (Z ⋙ DrinfeldCenter.forget C) a a' = (δ Z a a').f := Category.comp_id _
  rw [e]
  simpa [DrinfeldCenter.tensor_β] using (δ Z a a').comm c

/-- The crossing past an object of the image of the unit is the unitors. -/
theorem crossing_map_unit (c : C) :
    η (Z ⋙ DrinfeldCenter.forget C) ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv =
      ((Z.obj (𝟙_ B)).2.β c).hom ≫ c ◁ η (Z ⋙ DrinfeldCenter.forget C) := by
  have e : η (Z ⋙ DrinfeldCenter.forget C) = (η Z).f := Category.comp_id _
  rw [e]
  exact (η Z).comm c

/-- Tensoring on the right is linear for the right action through a functor to the centre, by
crossing backwards. -/
@[instance_reducible]
noncomputable def tensorRightRightLinearCrossing (c : C) :
    letI := restrictRightAction (Z ⋙ DrinfeldCenter.forget C) C
    (tensorRight c).RightLinear B :=
  letI := restrictRightAction (Z ⋙ DrinfeldCenter.forget C) C
  rightLinearOfIso
    (fun m a ↦ α_ m c (Z.obj a).1 ≪≫ whiskerLeftIso m ((Z.obj a).2.β c).symm ≪≫
      (α_ m (Z.obj a).1 c).symm)
    (fun _ _ _ g ↦ crossBack_natural ((Z.map g).comm c))
    (fun f a ↦ crossBack_natural_moved (β₁ := (Z.obj a).2.β c) f)
    (fun _ a a' ↦ crossBack_tensor (crossing_map_tensor Z a a' c))
    (fun _ ↦ crossBack_unit (crossing_map_unit Z c))

/-- Tensoring on the left is linear for the left action through a functor to the centre, by
crossing. -/
@[instance_reducible]
noncomputable def tensorLeftLeftLinearCrossing (d : C) :
    letI := restrictLeftAction (Z ⋙ DrinfeldCenter.forget C) C
    (tensorLeft d).LeftLinear B :=
  letI := restrictLeftAction (Z ⋙ DrinfeldCenter.forget C) C
  leftLinearOfIso
    (fun a m ↦ (α_ (Z.obj a).1 d m).symm ≪≫ whiskerRightIso ((Z.obj a).2.β d) m ≪≫
      α_ d (Z.obj a).1 m)
    (fun g _ ↦ cross_natural ((Z.map g).comm d))
    (fun a _ _ f ↦ cross_natural_moved (β₁ := (Z.obj a).2.β d) f)
    (fun a a' _ ↦ cross_tensor (crossing_map_tensor Z a a' d))
    (fun _ ↦ cross_unit (crossing_map_unit Z d))

end Canon
