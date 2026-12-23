import Canon.Other.Proofs.Category.Center.Dual
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Crossing of central objects in actions

An object of the image of a functor to the Drinfeld centre crosses any acting object, through its
half-braiding, naturally and compatibly with tensor products and units.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] (F : A ⥤ DrinfeldCenter C)
  {M : Type u₃} [Category.{v₃} M]

/-- A central object acting from the left crosses an acting object. -/
@[simps hom]
noncomputable def centralLeftCross [MonoidalLeftAction C M] (a : A) (c : C) (m : M) :
    (F.obj a).1 ⊙ₗ (c ⊙ₗ m) ≅ c ⊙ₗ ((F.obj a).1 ⊙ₗ m) where
  hom := (αₗ (F.obj a).1 c m).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ m ≫ (αₗ c (F.obj a).1 m).hom
  inv := (αₗ c (F.obj a).1 m).inv ≫ ((F.obj a).2.β c).inv ⊵ₗ m ≫ (αₗ (F.obj a).1 c m).hom
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- A central object acting from the right crosses an acting object. -/
@[simps hom]
noncomputable def centralRightCross [MonoidalRightAction C M] (m : M) (a : A) (c : C) :
    (m ⊙ᵣ (F.obj a).1) ⊙ᵣ c ≅ (m ⊙ᵣ c) ⊙ᵣ (F.obj a).1 where
  hom := (αᵣ m (F.obj a).1 c).inv ≫ m ⊴ᵣ ((F.obj a).2.β c).hom ≫ (αᵣ m c (F.obj a).1).hom
  inv := (αᵣ m c (F.obj a).1).inv ≫ m ⊴ᵣ ((F.obj a).2.β c).inv ≫ (αᵣ m (F.obj a).1 c).hom
  hom_inv_id := by simp
  inv_hom_id := by simp

section Left

variable [MonoidalLeftAction C M]

private theorem associator_hom_actionHomLeft (a b c : C) (m : M) :
    (α_ a b c).hom ⊵ₗ m = (αₗ (a ⊗ b) c m).hom ≫ (αₗ a b (c ⊙ₗ m)).hom ≫
      a ⊴ₗ (αₗ b c m).inv ≫ (αₗ a (b ⊗ c) m).inv := by
  rw [← cancel_mono (αₗ a (b ⊗ c) m).hom, ← cancel_mono (a ⊴ₗ (αₗ b c m).hom)]
  simp

private theorem associator_inv_actionHomLeft (a b c : C) (m : M) :
    (α_ a b c).inv ⊵ₗ m = (αₗ a (b ⊗ c) m).hom ≫ a ⊴ₗ (αₗ b c m).hom ≫
      (αₗ a b (c ⊙ₗ m)).inv ≫ (αₗ (a ⊗ b) c m).inv := by
  rw [← cancel_epi ((α_ a b c).hom ⊵ₗ m)]
  simp

private theorem tensor_cross_actionHomLeft {X x y c : C} {m : M} {β : X ⊗ c ⟶ c ⊗ X}
    {βx : x ⊗ c ⟶ c ⊗ x} {βy : y ⊗ c ⟶ c ⊗ y} (d : X ⟶ x ⊗ y)
    (h : d ▷ c ≫ (α_ x y c).hom ≫ x ◁ βy ≫ (α_ x c y).inv ≫ βx ▷ y ≫ (α_ c x y).hom =
      β ≫ c ◁ d) :
    ((αₗ X c m).inv ≫ β ⊵ₗ m ≫ (αₗ c X m).hom) ≫
        c ⊴ₗ (d ⊵ₗ m ≫ (αₗ x y m).hom) =
      (d ⊵ₗ (c ⊙ₗ m) ≫ (αₗ x y (c ⊙ₗ m)).hom) ≫
        x ⊴ₗ ((αₗ y c m).inv ≫ βy ⊵ₗ m ≫ (αₗ c y m).hom) ≫
          (αₗ x c (y ⊙ₗ m)).inv ≫ βx ⊵ₗ (y ⊙ₗ m) ≫ (αₗ c x (y ⊙ₗ m)).hom := by
  have h' := congrArg (· ⊵ₗ m) h
  simp only [MonoidalLeftAction.comp_actionHomLeft, associator_hom_actionHomLeft,
    associator_inv_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [← cancel_epi (αₗ X c m).hom, ← cancel_mono (c ⊴ₗ (αₗ x y m).inv),
    ← cancel_mono (αₗ c (x ⊗ y) m).inv]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalLeftAction.actionHomRight_hom_inv_assoc]
  exact h'.symm

private theorem unit_cross_actionHomLeft {X c : C} {m : M} {β : X ⊗ c ⟶ c ⊗ X} (d : X ⟶ 𝟙_ C)
    (h : d ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv = β ≫ c ◁ d) :
    ((αₗ X c m).inv ≫ β ⊵ₗ m ≫ (αₗ c X m).hom) ≫ c ⊴ₗ (d ⊵ₗ m ≫ (λₗ m).hom) =
      d ⊵ₗ (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).hom := by
  have h' := congrArg (· ⊵ₗ m) ((Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans h))
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom,
    MonoidalLeftAction.rightUnitor_actionHom, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [← cancel_epi (αₗ X c m).hom]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc]
  exact h'.symm

theorem centralLeftCross_naturality_left {a a' : A} (f : a ⟶ a') (c : C) (m : M) :
    (F.map f).f ⊵ₗ (c ⊙ₗ m) ≫ (centralLeftCross F a' c m).hom =
      (centralLeftCross F a c m).hom ≫ c ⊴ₗ ((F.map f).f ⊵ₗ m) := by
  have h := congrArg (· ⊵ₗ m) ((F.map f).comm c)
  simp at h
  simp [reassoc_of% h]

theorem centralLeftCross_naturality_middle (a : A) {c c' : C} (φ : c ⟶ c') (m : M) :
    (F.obj a).1 ⊴ₗ (φ ⊵ₗ m) ≫ (centralLeftCross F a c' m).hom =
      (centralLeftCross F a c m).hom ≫ φ ⊵ₗ ((F.obj a).1 ⊙ₗ m) := by
  have h := congrArg (· ⊵ₗ m) ((F.obj a).2.naturality φ)
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    Category.assoc] at h
  rw [← cancel_epi (αₗ (F.obj a).1 c m).hom]
  simp [reassoc_of% h]

theorem centralLeftCross_naturality_right (a : A) (c : C) {m m' : M} (g : m ⟶ m') :
    (F.obj a).1 ⊴ₗ (c ⊴ₗ g) ≫ (centralLeftCross F a c m').hom =
      (centralLeftCross F a c m).hom ≫ c ⊴ₗ ((F.obj a).1 ⊴ₗ g) := by
  have h := MonoidalLeftAction.action_exchange ((F.obj a).2.β c).hom g
  simp at h
  rw [← cancel_epi (αₗ (F.obj a).1 c m).hom, ← cancel_mono (αₗ c (F.obj a).1 m').inv]
  simp [h]

theorem centralLeftCross_tensor (a : A) (c c' : C) (m : M) :
    (centralLeftCross F a (c ⊗ c') m).hom ≫ (αₗ c c' ((F.obj a).1 ⊙ₗ m)).hom =
      (F.obj a).1 ⊴ₗ (αₗ c c' m).hom ≫ (centralLeftCross F a c (c' ⊙ₗ m)).hom ≫
        c ⊴ₗ (centralLeftCross F a c' m).hom := by
  simp only [centralLeftCross_hom, HalfBraiding.monoidal, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp, associator_hom_actionHomLeft,
    associator_inv_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem centralLeftCross_unit (a : A) (m : M) :
    (centralLeftCross F a (𝟙_ C) m).hom ≫ (λₗ ((F.obj a).1 ⊙ₗ m)).hom =
      (F.obj a).1 ⊴ₗ (λₗ m).hom := by
  have h : ((F.obj a).2.β (𝟙_ C)).hom ≫ (λ_ (F.obj a).1).hom = (ρ_ (F.obj a).1).hom :=
    (congrArg (· ≫ _) (DrinfeldCenter.halfBraiding_unit (F.obj a).2)).trans (by simp)
  have h' := congrArg (· ⊵ₗ m) h
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom,
    MonoidalLeftAction.rightUnitor_actionHom] at h'
  simp only [centralLeftCross_hom, Category.assoc, h', Iso.inv_hom_id_assoc]

variable [MonoidalCategory A] [F.Monoidal]

theorem centralLeftCross_tensorObj (a a' : A) (c : C) (m : M) :
    (centralLeftCross F (a ⊗ a') c m).hom ≫
        c ⊴ₗ ((δ F a a').f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj a').1 m).hom) =
      ((δ F a a').f ⊵ₗ (c ⊙ₗ m) ≫ (αₗ (F.obj a).1 (F.obj a').1 (c ⊙ₗ m)).hom) ≫
        (F.obj a).1 ⊴ₗ (centralLeftCross F a' c m).hom ≫
          (centralLeftCross F a c ((F.obj a').1 ⊙ₗ m)).hom := by
  refine tensor_cross_actionHomLeft (δ F a a').f ?_
  simpa [DrinfeldCenter.tensor_β] using (δ F a a').comm c

theorem centralLeftCross_unitObj (c : C) (m : M) :
    (centralLeftCross F (𝟙_ A) c m).hom ≫ c ⊴ₗ ((η F).f ⊵ₗ m ≫ (λₗ m).hom) =
      (η F).f ⊵ₗ (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).hom := by
  refine unit_cross_actionHomLeft (η F).f ?_
  simpa using (η F).comm c

end Left

section Right

variable [MonoidalRightAction C M]

private theorem actionHomRight_associator_hom (m : M) (a b c : C) :
    m ⊴ᵣ (α_ a b c).hom = (αᵣ m (a ⊗ b) c).hom ≫ (αᵣ m a b).hom ⊵ᵣ c ≫
      (αᵣ (m ⊙ᵣ a) b c).inv ≫ (αᵣ m a (b ⊗ c)).inv := by
  rw [← cancel_mono (αᵣ m a (b ⊗ c)).hom, ← cancel_mono (αᵣ (m ⊙ᵣ a) b c).hom]
  simp

private theorem actionHomRight_associator_inv (m : M) (a b c : C) :
    m ⊴ᵣ (α_ a b c).inv = (αᵣ m a (b ⊗ c)).hom ≫ (αᵣ (m ⊙ᵣ a) b c).hom ≫
      (αᵣ m a b).inv ⊵ᵣ c ≫ (αᵣ m (a ⊗ b) c).inv := by
  rw [← cancel_epi (m ⊴ᵣ (α_ a b c).hom)]
  simp

private theorem actionHomRight_tensor_cross {X x y c : C} {m : M} {β : X ⊗ c ⟶ c ⊗ X}
    {βx : x ⊗ c ⟶ c ⊗ x} {βy : y ⊗ c ⟶ c ⊗ y} (d : X ⟶ x ⊗ y)
    (h : d ▷ c ≫ (α_ x y c).hom ≫ x ◁ βy ≫ (α_ x c y).inv ≫ βx ▷ y ≫ (α_ c x y).hom =
      β ≫ c ◁ d) :
    ((αᵣ m X c).inv ≫ m ⊴ᵣ β ≫ (αᵣ m c X).hom) ≫
        (m ⊙ᵣ c) ⊴ᵣ d ≫ (αᵣ (m ⊙ᵣ c) x y).hom =
      (m ⊴ᵣ d ≫ (αᵣ m x y).hom) ⊵ᵣ c ≫
        ((αᵣ (m ⊙ᵣ x) y c).inv ≫ (m ⊙ᵣ x) ⊴ᵣ βy ≫ (αᵣ (m ⊙ᵣ x) c y).hom) ≫
          ((αᵣ m x c).inv ≫ m ⊴ᵣ βx ≫ (αᵣ m c x).hom) ⊵ᵣ y := by
  have h' := congrArg (m ⊴ᵣ ·) h
  simp only [MonoidalRightAction.actionHomRight_comp, actionHomRight_associator_hom,
    actionHomRight_associator_inv, MonoidalRightAction.actionHomRight_whiskerRight,
    MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [← cancel_epi (αᵣ m X c).hom, ← cancel_mono (αᵣ (m ⊙ᵣ c) x y).inv,
    ← cancel_mono (αᵣ m c (x ⊗ y)).inv]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.hom_inv_id_assoc]
  exact h'.symm

private theorem actionHomRight_unit_cross {X c : C} {m : M} {β : X ⊗ c ⟶ c ⊗ X} (d : X ⟶ 𝟙_ C)
    (h : d ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv = β ≫ c ◁ d) :
    ((αᵣ m X c).inv ≫ m ⊴ᵣ β ≫ (αᵣ m c X).hom) ≫ (m ⊙ᵣ c) ⊴ᵣ d ≫ (ρᵣ (m ⊙ᵣ c)).hom =
      (m ⊴ᵣ d ≫ (ρᵣ m).hom) ⊵ᵣ c := by
  have h' := congrArg (m ⊴ᵣ ·) ((Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans h))
  simp only [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHom_leftUnitor,
    MonoidalRightAction.actionHom_rightUnitor, MonoidalRightAction.actionHomRight_whiskerRight,
    MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [← cancel_epi (αᵣ m X c).hom]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.hom_inv_id_assoc]
  exact h'.symm

theorem centralRightCross_naturality_left {m m' : M} (g : m ⟶ m') (a : A) (c : C) :
    (g ⊵ᵣ (F.obj a).1) ⊵ᵣ c ≫ (centralRightCross F m' a c).hom =
      (centralRightCross F m a c).hom ≫ (g ⊵ᵣ c) ⊵ᵣ (F.obj a).1 := by
  have h := MonoidalRightAction.action_exchange g ((F.obj a).2.β c).hom
  simp at h
  rw [← cancel_epi (αᵣ m (F.obj a).1 c).hom, ← cancel_mono (αᵣ m' c (F.obj a).1).inv]
  simp [h]

theorem centralRightCross_naturality_middle (m : M) {a a' : A} (f : a ⟶ a') (c : C) :
    (m ⊴ᵣ (F.map f).f) ⊵ᵣ c ≫ (centralRightCross F m a' c).hom =
      (centralRightCross F m a c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ (F.map f).f := by
  have h := congrArg (m ⊴ᵣ ·) ((F.map f).comm c)
  simp at h
  rw [← cancel_epi (αᵣ m (F.obj a).1 c).hom]
  simp [reassoc_of% h]

theorem centralRightCross_naturality_right (m : M) (a : A) {c c' : C} (φ : c ⟶ c') :
    (m ⊙ᵣ (F.obj a).1) ⊴ᵣ φ ≫ (centralRightCross F m a c').hom =
      (centralRightCross F m a c).hom ≫ (m ⊴ᵣ φ) ⊵ᵣ (F.obj a).1 := by
  have h := congrArg (m ⊴ᵣ ·) ((F.obj a).2.naturality φ)
  simp only [MonoidalRightAction.actionHomRight_comp] at h
  simp [reassoc_of% h]

theorem centralRightCross_tensor (m : M) (a : A) (c c' : C) :
    (centralRightCross F m a (c ⊗ c')).hom ≫ (αᵣ m c c').hom ⊵ᵣ (F.obj a).1 =
      (αᵣ (m ⊙ᵣ (F.obj a).1) c c').hom ≫ (centralRightCross F m a c).hom ⊵ᵣ c' ≫
        (centralRightCross F (m ⊙ᵣ c) a c').hom := by
  simp only [centralRightCross_hom, HalfBraiding.monoidal, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.actionHomRight_comp, actionHomRight_associator_hom,
    actionHomRight_associator_inv, MonoidalRightAction.actionHomRight_whiskerRight,
    MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id,
    MonoidalRightAction.inv_hom_actionHomLeft]

theorem centralRightCross_unit (m : M) (a : A) :
    (centralRightCross F m a (𝟙_ C)).hom ≫ (ρᵣ m).hom ⊵ᵣ (F.obj a).1 =
      (ρᵣ (m ⊙ᵣ (F.obj a).1)).hom := by
  have h : ((F.obj a).2.β (𝟙_ C)).hom ≫ (λ_ (F.obj a).1).hom = (ρ_ (F.obj a).1).hom :=
    (congrArg (· ≫ _) (DrinfeldCenter.halfBraiding_unit (F.obj a).2)).trans (by simp)
  have h' := congrArg (m ⊴ᵣ ·) h
  simp only [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHom_leftUnitor,
    MonoidalRightAction.actionHom_rightUnitor] at h'
  simp only [centralRightCross_hom, Category.assoc, h', Iso.inv_hom_id_assoc]

variable [MonoidalCategory A] [F.Monoidal]

theorem centralRightCross_tensorObj (m : M) (a a' : A) (c : C) :
    (centralRightCross F m (a ⊗ a') c).hom ≫
        (m ⊙ᵣ c) ⊴ᵣ (δ F a a').f ≫ (αᵣ (m ⊙ᵣ c) (F.obj a).1 (F.obj a').1).hom =
      (m ⊴ᵣ (δ F a a').f ≫ (αᵣ m (F.obj a).1 (F.obj a').1).hom) ⊵ᵣ c ≫
        (centralRightCross F (m ⊙ᵣ (F.obj a).1) a' c).hom ≫
          (centralRightCross F m a c).hom ⊵ᵣ (F.obj a').1 := by
  refine actionHomRight_tensor_cross (δ F a a').f ?_
  simpa [DrinfeldCenter.tensor_β] using (δ F a a').comm c

theorem centralRightCross_unitObj (m : M) (c : C) :
    (centralRightCross F m (𝟙_ A) c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ (η F).f ≫ (ρᵣ (m ⊙ᵣ c)).hom =
      (m ⊴ᵣ (η F).f ≫ (ρᵣ m).hom) ⊵ᵣ c := by
  refine actionHomRight_unit_cross (η F).f ?_
  simpa using (η F).comm c

end Right

end Canon
