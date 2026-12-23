/-
Functors on a braided monoidal category with loops.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Functors with loops

Let `G` be a functor on a braided monoidal category.  A loop takes the second of two discs once
round the annulus: it is an automorphism of `G (x ⊗ y)`, natural in both discs, and two discs that
go round together may do so one by one.

* `Supplements.Loops.cross x y z`: the braiding of the last two of three factors.
* `Supplements.Loops.LoopedFunctor X L`: the functors with loops.
* `Supplements.Loops.LoopedFunctor.left`, `Supplements.Loops.LoopedFunctor.right`: the same
  functor, with a further disc on the left or on the right.
* `Supplements.Loops.LoopedFunctor.reflection`: the loops of two discs commute.
-/

open CategoryTheory MonoidalCategory

namespace Supplements.Loops

universe v u v' u'

section Cross

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] [BraidedCategory X]

/-- The braiding of the last two of three factors. -/
def cross (x y z : X) : (x ⊗ y) ⊗ z ≅ (x ⊗ z) ⊗ y :=
  α_ x y z ≪≫ whiskerLeftIso x (β_ y z) ≪≫ (α_ x z y).symm

theorem cross_hom (x y z : X) :
    (cross x y z).hom = (α_ x y z).hom ≫ x ◁ (β_ y z).hom ≫ (α_ x z y).inv := rfl

theorem cross_naturality_left {x x' : X} (f : x ⟶ x') (y z : X) :
    f ▷ y ▷ z ≫ (cross x' y z).hom = (cross x y z).hom ≫ f ▷ z ▷ y := by
  rw [cross_hom, cross_hom, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left, Category.assoc, Category.assoc]

theorem cross_naturality_middle (x : X) {y y' : X} (g : y ⟶ y') (z : X) :
    (x ◁ g) ▷ z ≫ (cross x y' z).hom = (cross x y z).hom ≫ (x ⊗ z) ◁ g := by
  have h := BraidedCategory.braiding_naturality_left g z
  calc _ = 𝟙 _ ⊗≫ x ◁ (g ▷ z ≫ (β_ y' z).hom) ⊗≫ 𝟙 _ := by
        simp only [cross_hom]
        monoidal
    _ = _ := by
        rw [h]
        simp only [cross_hom]
        monoidal

theorem cross_naturality_right (x y : X) {z z' : X} (h : z ⟶ z') :
    (x ⊗ y) ◁ h ≫ (cross x y z').hom = (cross x y z).hom ≫ (x ◁ h) ▷ y := by
  have h' := BraidedCategory.braiding_naturality_right y h
  calc _ = 𝟙 _ ⊗≫ x ◁ (y ◁ h ≫ (β_ y z').hom) ⊗≫ 𝟙 _ := by
        simp only [cross_hom]
        monoidal
    _ = _ := by
        rw [h']
        simp only [cross_hom]
        monoidal

theorem cross_tensor_right (x y z w : X) : (cross x y (z ⊗ w)).hom =
    (α_ _ _ _).inv ≫ (cross x y z).hom ▷ w ≫ (cross (x ⊗ z) y w).hom ≫ (α_ x z w).hom ▷ y := by
  simp only [cross_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

theorem cross_tensor_middle (x y z w : X) : (cross x (y ⊗ z) w).hom =
    (α_ x y z).inv ▷ w ≫ (cross (x ⊗ y) z w).hom ≫ (cross x y w).hom ▷ z ≫ (α_ _ _ _).hom := by
  simp only [cross_hom, BraidedCategory.braiding_tensor_left_hom]
  monoidal

theorem cross_yang_baxter (x y z w : X) :
    (cross x y z).hom ▷ w ≫ (cross (x ⊗ z) y w).hom ≫ (cross x z w).hom ▷ y =
      (cross (x ⊗ y) z w).hom ≫ (cross x y w).hom ▷ z ≫ (cross (x ⊗ w) y z).hom := by
  have := BraidedCategory.yang_baxter' y z w
  calc _ = 𝟙 _ ⊗≫ x ◁ ((β_ y z).hom ▷ w ⊗≫ z ◁ (β_ y w).hom ⊗≫ (β_ z w).hom ▷ y) ⊗≫ 𝟙 _ := by
        simp only [cross_hom]
        monoidal
    _ = _ := by
        rw [this]
        simp only [cross_hom]
        monoidal

end Cross

variable (X : Type u) [Category.{v} X] [MonoidalCategory X] [BraidedCategory X]
  (L : Type u') [Category.{v'} L]

/-- A functor on a braided monoidal category, with loops. -/
structure LoopedFunctor where
  /-- The functor. -/
  functor : X ⥤ L
  /-- The disc `y` beside `x` goes once round the annulus. -/
  loop (x y : X) : functor.obj (x ⊗ y) ≅ functor.obj (x ⊗ y)
  loop_left {x x' : X} (f : x ⟶ x') (y : X) :
    functor.map (f ▷ y) ≫ (loop x' y).hom = (loop x y).hom ≫ functor.map (f ▷ y)
  loop_right (x : X) {y y' : X} (g : y ⟶ y') :
    functor.map (x ◁ g) ≫ (loop x y').hom = (loop x y).hom ≫ functor.map (x ◁ g)
  loop_tensor (x y z : X) : (loop x (y ⊗ z)).hom = functor.map (α_ x y z).inv ≫
    (loop (x ⊗ y) z).hom ≫ functor.map (cross x y z).hom ≫ (loop (x ⊗ z) y).hom ≫
      functor.map ((cross x z y).hom ≫ (α_ x y z).hom ≫ x ◁ ((β_ y z).hom ≫ (β_ z y).hom))

namespace LoopedFunctor

variable {X L} (Φ : LoopedFunctor X L)

attribute [reassoc] loop_left loop_right

/-- The functor with loops that has a further disc `w` on the right. -/
def right (w : X) : LoopedFunctor X L where
  functor := tensorRight w ⋙ Φ.functor
  loop x y := Φ.functor.mapIso (cross x y w) ≪≫ Φ.loop (x ⊗ w) y ≪≫ Φ.functor.mapIso (cross x w y)
  loop_left {x x'} f y := by
    change Φ.functor.map (f ▷ y ▷ w) ≫ Φ.functor.map (cross x' y w).hom ≫
      (Φ.loop (x' ⊗ w) y).hom ≫ Φ.functor.map (cross x' w y).hom = (Φ.functor.map _ ≫ _ ≫
        Φ.functor.map _) ≫ Φ.functor.map (f ▷ y ▷ w)
    rw [← Φ.functor.map_comp_assoc, cross_naturality_left, Functor.map_comp, Category.assoc,
      Φ.loop_left_assoc, ← Φ.functor.map_comp, Category.assoc, Category.assoc,
      ← Φ.functor.map_comp, cross_naturality_left]
  loop_right x {y y'} g := by
    change Φ.functor.map ((x ◁ g) ▷ w) ≫ Φ.functor.map (cross x y' w).hom ≫
      (Φ.loop (x ⊗ w) y').hom ≫ Φ.functor.map (cross x w y').hom = (Φ.functor.map _ ≫ _ ≫
        Φ.functor.map _) ≫ Φ.functor.map ((x ◁ g) ▷ w)
    rw [← Φ.functor.map_comp_assoc, cross_naturality_middle, Functor.map_comp, Category.assoc,
      Φ.loop_right_assoc, ← Φ.functor.map_comp, Category.assoc, Category.assoc,
      ← Φ.functor.map_comp, cross_naturality_right]
  loop_tensor x y z := by
    have h₁ : (cross x (y ⊗ z) w).hom ≫ (α_ _ _ _).inv = (α_ x y z).inv ▷ w ≫
        (cross (x ⊗ y) z w).hom ≫ (cross x y w).hom ▷ z := by
      rw [cross_tensor_middle]
      simp
    have h₂ := cross_yang_baxter x y w z
    have h₃ : (cross (x ⊗ w) z y).hom ≫ (α_ _ _ _).hom ≫ (x ⊗ w) ◁ ((β_ y z).hom ≫ (β_ z y).hom) ≫
        (cross x w (y ⊗ z)).hom = (cross x w z).hom ▷ y ≫ (cross (x ⊗ z) w y).hom ≫
          (cross x z y).hom ▷ w ≫ (α_ x y z).hom ▷ w ≫
            (x ◁ ((β_ y z).hom ≫ (β_ z y).hom)) ▷ w := by
      rw [cross_naturality_right, cross_tensor_right]
      have h := cross_yang_baxter x w z y
      simp [reassoc_of% h]
    have e₁ := congrArg Φ.functor.map h₁
    have e₂ := congrArg Φ.functor.map h₂
    have e₃ := congrArg Φ.functor.map h₃
    have n₁ := Φ.loop_left (cross x y w).hom z
    have n₂ := Φ.loop_left (cross x w z).hom y
    simp only [Functor.map_comp] at e₁ e₂ e₃
    change Φ.functor.map (cross x (y ⊗ z) w).hom ≫ (Φ.loop (x ⊗ w) (y ⊗ z)).hom ≫
        Φ.functor.map (cross x w (y ⊗ z)).hom = Φ.functor.map ((α_ x y z).inv ▷ w) ≫
      (Φ.functor.map (cross (x ⊗ y) z w).hom ≫ (Φ.loop ((x ⊗ y) ⊗ w) z).hom ≫
        Φ.functor.map (cross (x ⊗ y) w z).hom) ≫ Φ.functor.map ((cross x y z).hom ▷ w) ≫
      (Φ.functor.map (cross (x ⊗ z) y w).hom ≫ (Φ.loop ((x ⊗ z) ⊗ w) y).hom ≫
        Φ.functor.map (cross (x ⊗ z) w y).hom) ≫ Φ.functor.map (((cross x z y).hom ≫
          (α_ x y z).hom ≫ x ◁ ((β_ y z).hom ≫ (β_ z y).hom)) ▷ w)
    simp only [Functor.map_comp, Category.assoc, comp_whiskerRight, Φ.loop_tensor,
      MonoidalCategory.whiskerLeft_comp] at e₁ e₂ e₃ ⊢
    rw [reassoc_of% e₁, reassoc_of% n₁, ← reassoc_of% e₂, reassoc_of% n₂, e₃]

/-- The functor with loops that has a further disc `w` on the left. -/
def left (w : X) : LoopedFunctor X L where
  functor := tensorLeft w ⋙ Φ.functor
  loop x y := Φ.functor.mapIso (α_ w x y).symm ≪≫ Φ.loop (w ⊗ x) y ≪≫ Φ.functor.mapIso (α_ w x y)
  loop_left {x x'} f y := by
    change Φ.functor.map (w ◁ f ▷ y) ≫ Φ.functor.map (α_ w x' y).inv ≫
      (Φ.loop (w ⊗ x') y).hom ≫ Φ.functor.map (α_ w x' y).hom = (Φ.functor.map _ ≫ _ ≫
        Φ.functor.map _) ≫ Φ.functor.map (w ◁ f ▷ y)
    rw [← Φ.functor.map_comp_assoc, associator_inv_naturality_middle, Functor.map_comp,
      Category.assoc, Φ.loop_left_assoc, ← Φ.functor.map_comp, Category.assoc, Category.assoc,
      ← Φ.functor.map_comp, associator_naturality_middle]
    rfl
  loop_right x {y y'} g := by
    change Φ.functor.map (w ◁ x ◁ g) ≫ Φ.functor.map (α_ w x y').inv ≫
      (Φ.loop (w ⊗ x) y').hom ≫ Φ.functor.map (α_ w x y').hom = (Φ.functor.map _ ≫ _ ≫
        Φ.functor.map _) ≫ Φ.functor.map (w ◁ x ◁ g)
    rw [← Φ.functor.map_comp_assoc, associator_inv_naturality_right, Functor.map_comp,
      Category.assoc, Φ.loop_right_assoc, ← Φ.functor.map_comp, Category.assoc, Category.assoc,
      ← Φ.functor.map_comp, associator_naturality_right]
    rfl
  loop_tensor x y z := by
    have h₁ : (α_ w x (y ⊗ z)).inv ≫ (α_ (w ⊗ x) y z).inv = w ◁ (α_ x y z).inv ≫
        (α_ w (x ⊗ y) z).inv ≫ (α_ w x y).inv ▷ z := by
      monoidal
    have h₂ : (α_ w x y).inv ▷ z ≫ (cross (w ⊗ x) y z).hom ≫ (α_ w x z).hom ▷ y =
        (α_ w (x ⊗ y) z).hom ≫ w ◁ (cross x y z).hom ≫ (α_ w (x ⊗ z) y).inv := by
      simp only [cross_hom]
      monoidal
    have h₃ : (cross (w ⊗ x) z y).hom ≫ (α_ _ _ _).hom ≫ (w ⊗ x) ◁ ((β_ y z).hom ≫ (β_ z y).hom) ≫
        (α_ w x (y ⊗ z)).hom = (α_ w x z).hom ▷ y ≫ (α_ w (x ⊗ z) y).hom ≫
          w ◁ ((cross x z y).hom ≫ (α_ x y z).hom ≫ x ◁ ((β_ y z).hom ≫ (β_ z y).hom)) := by
      simp only [cross_hom]
      monoidal
    have e₁ := congrArg Φ.functor.map h₁
    have e₂ := congrArg Φ.functor.map h₂
    have e₃ := congrArg Φ.functor.map h₃
    have n₁ := Φ.loop_left (α_ w x y).inv z
    have n₂ := Φ.loop_left (α_ w x z).hom y
    change Φ.functor.map (α_ w x (y ⊗ z)).inv ≫ (Φ.loop (w ⊗ x) (y ⊗ z)).hom ≫
        Φ.functor.map (α_ w x (y ⊗ z)).hom = Φ.functor.map (w ◁ (α_ x y z).inv) ≫
      (Φ.functor.map (α_ w (x ⊗ y) z).inv ≫ (Φ.loop (w ⊗ x ⊗ y) z).hom ≫
        Φ.functor.map (α_ w (x ⊗ y) z).hom) ≫ Φ.functor.map (w ◁ (cross x y z).hom) ≫
      (Φ.functor.map (α_ w (x ⊗ z) y).inv ≫ (Φ.loop (w ⊗ x ⊗ z) y).hom ≫
        Φ.functor.map (α_ w (x ⊗ z) y).hom) ≫ Φ.functor.map (w ◁ ((cross x z y).hom ≫
          (α_ x y z).hom ≫ x ◁ ((β_ y z).hom ≫ (β_ z y).hom)))
    simp only [Functor.map_comp, Category.assoc, Φ.loop_tensor,
      MonoidalCategory.whiskerLeft_comp] at e₁ e₂ e₃ ⊢
    rw [reassoc_of% e₁, reassoc_of% n₁, ← reassoc_of% e₂, reassoc_of% n₂, e₃]

/-- The loops of two discs commute. -/
theorem reflection (x y z : X) : (Φ.loop (x ⊗ y) z).hom ≫ Φ.functor.map (cross x y z).hom ≫
      (Φ.loop (x ⊗ z) y).hom ≫ Φ.functor.map (cross x z y).hom =
    Φ.functor.map (cross x y z).hom ≫ (Φ.loop (x ⊗ z) y).hom ≫ Φ.functor.map (cross x z y).hom ≫
      (Φ.loop (x ⊗ y) z).hom := by
  have h₁ : x ◁ (β_ y z).hom ≫ (α_ x z y).inv = (α_ x y z).inv ≫ (cross x y z).hom := by
    simp [cross_hom]
  have h₂ : (α_ x y z).hom ≫ x ◁ (β_ y z).hom = (cross x y z).hom ≫ (α_ x z y).hom := by
    simp [cross_hom]
  have e₁ := congrArg Φ.functor.map h₁
  have e₂ := congrArg Φ.functor.map h₂
  have h := Φ.loop_right x (β_ y z).hom
  simp only [Φ.loop_tensor, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc] at e₁ e₂ h
  rw [reassoc_of% e₁, reassoc_of% e₂, cancel_epi] at h
  simpa only [← Category.assoc, cancel_mono] using h.symm

end LoopedFunctor

end Supplements.Loops
