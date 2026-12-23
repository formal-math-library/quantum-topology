/-
Families of morphisms in a braided category which carry a marked bundle of strands.
-/
import Canon.Lemmas.Pivotal.Trace
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Linked families in a braided category

A family of morphisms `Φ B : L ⊗ B ⟶ M ⊗ B`, one for each object `B`, is linked when `B` runs
through `Φ B` as one bundle which winds round an object.  In a braided category with left duals
such families are composed, and a bundle that winds round several objects, in either sense, can be
led once round a single object.  The family `Φ` records a tangle with a marked strand together with
all parallels of that strand.

## Main definitions

* `CategoryTheory.LinkedFamily.clasp`: the full twist of two objects round each other.
* `CategoryTheory.LinkedFamily.IsLinked`: linked families.

## Main results

* `CategoryTheory.LinkedFamily.IsLinked.comp`: linked families are composed.
* `CategoryTheory.LinkedFamily.isLinked_rightPartialTrace`: closed strands round the marked bundle.
-/

universe v u

open CategoryTheory MonoidalCategory Pivotal

namespace CategoryTheory.LinkedFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The full twist of two objects round each other, without the twists of the two. -/
def clasp (A B : C) : A ⊗ B ⟶ A ⊗ B :=
  (β_ A B).hom ≫ (β_ B A).hom

/-- A morphism beside which an object passes, or which passes it. -/
theorem braiding_conj {A B : C} (F : A ⊗ B ⟶ A ⊗ B) (D : C) :
    𝟙 ((A ⊗ D) ⊗ B) ⊗≫ A ◁ (β_ D B).hom ⊗≫ F ▷ D ⊗≫ A ◁ (β_ D B).inv ⊗≫ 𝟙 ((A ⊗ D) ⊗ B) =
      𝟙 _ ⊗≫ (β_ D A).inv ▷ B ⊗≫ D ◁ F ⊗≫ (β_ D A).hom ▷ B ⊗≫ 𝟙 _ := by
  have h : F ▷ D = (β_ D (A ⊗ B)).inv ≫ D ◁ F ≫ (β_ D (A ⊗ B)).hom := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  rw [h, BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
  calc _ = 𝟙 _ ⊗≫ A ◁ ((β_ D B).hom ≫ (β_ D B).inv) ⊗≫ (β_ D A).inv ▷ B ⊗≫ D ◁ F ⊗≫
        (β_ D A).hom ▷ B ⊗≫ A ◁ ((β_ D B).hom ≫ (β_ D B).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- A bundle winds round two objects: round the first, passing the second, then round the
second. -/
theorem clasp_tensor (A A' B : C) :
    clasp (A ⊗ A') B = 𝟙 _ ⊗≫ A ◁ (β_ A' B).hom ⊗≫ clasp A B ▷ A' ⊗≫ A ◁ (β_ A' B).inv ⊗≫
      A ◁ clasp A' B ⊗≫ 𝟙 _ := by
  simp only [clasp, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ (β_ A' B).hom ⊗≫ (β_ A B).hom ▷ A' ⊗≫ (β_ B A).hom ▷ A' ⊗≫
        A ◁ ((β_ A' B).inv ≫ (β_ A' B).hom) ⊗≫ A ◁ (β_ B A').hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        monoidal

theorem clasp_naturality_left {A A' : C} (f : A ⟶ A') (B : C) :
    f ▷ B ≫ clasp A' B = clasp A B ≫ f ▷ B := by
  rw [clasp, clasp, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc]

theorem clasp_unit (B : C) : clasp (𝟙_ C) B = 𝟙 _ := by
  rw [clasp, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- The morphisms `Φ B` carry a marked bundle `B` which winds once round an object `A` and is
straight otherwise. -/
def IsLinked {L M : C} (Φ : ∀ B : C, L ⊗ B ⟶ M ⊗ B) : Prop :=
  ∃ (N A : C) (u : L ⟶ N ⊗ A) (v : N ⊗ A ⟶ M), ∀ B,
    Φ B = u ▷ B ⊗≫ N ◁ clasp A B ⊗≫ v ▷ B

theorem IsLinked.congr {L M : C} {Φ Ψ : ∀ B : C, L ⊗ B ⟶ M ⊗ B} (hΦ : IsLinked Φ)
    (h : ∀ B, Φ B = Ψ B) : IsLinked Ψ := by
  have e : Φ = Ψ := funext h
  rwa [← e]

/-- A morphism beside the marked bundle. -/
theorem isLinked_whiskerRight {L M : C} (f : L ⟶ M) : IsLinked fun B => f ▷ B := by
  refine ⟨L, 𝟙_ C, (ρ_ L).inv, (ρ_ L).hom ≫ f, fun B => ?_⟩
  rw [clasp_unit]
  monoidal

/-- The marked bundle winds round an object. -/
theorem isLinked_clasp (N A : C) :
    IsLinked fun B => (α_ N A B).hom ≫ N ◁ clasp A B ≫ (α_ N A B).inv :=
  ⟨N, A, 𝟙 _, 𝟙 _, fun B => by monoidal⟩

section Dual

variable {A D : C} [ExactPairing D A]

/-- The marked bundle winds round a strand that is pulled down from above. -/
theorem clasp_pulled (B : C) :
    clasp A B = 𝟙 _ ⊗≫ A ◁ η_ D A ▷ B ⊗≫ (A ⊗ D) ◁ clasp A B ⊗≫ ε_ D A ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ η_ D A ▷ B ⊗≫ ((A ⊗ D) ◁ clasp A B ≫ ε_ D A ▷ (A ⊗ B)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ D A ⊗≫ ε_ D A ▷ A) ▷ B ⊗≫ clasp A B := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

/-- The marked bundle winds round two objects, one after the other. -/
theorem clasp_comp_clasp (A₁ B : C) :
    clasp A₁ B ⊗≫ A₁ ◁ η_ D A ▷ B ⊗≫ (A₁ ⊗ D) ◁ clasp A B =
      𝟙 _ ⊗≫ A₁ ◁ η_ D A ▷ B ⊗≫ (β_ D A₁).inv ▷ (A ⊗ B) ⊗≫ D ◁ clasp (A₁ ⊗ A) B ⊗≫
        (β_ D A₁).hom ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ A₁ ◁ η_ D A ▷ B ⊗≫ ((β_ D A₁).inv ▷ (A ⊗ B) ≫ (D ⊗ A₁) ◁ (β_ A B).hom) ⊗≫
        D ◁ clasp A₁ B ▷ A ⊗≫ (D ⊗ A₁) ◁ (β_ A B).inv ⊗≫
        ((D ⊗ A₁) ◁ clasp A B ≫ (β_ D A₁).hom ▷ (A ⊗ B)) ⊗≫ 𝟙 _ := by
        rw [clasp_tensor]
        monoidal
    _ = 𝟙 _ ⊗≫ A₁ ◁ η_ D A ▷ B ⊗≫ (A₁ ⊗ D) ◁ (β_ A B).hom ⊗≫ (β_ D A₁).inv ▷ (B ⊗ A) ⊗≫
        D ◁ clasp A₁ B ▷ A ⊗≫ ((D ⊗ A₁) ◁ (β_ A B).inv ≫ (β_ D A₁).hom ▷ (A ⊗ B)) ⊗≫
        (A₁ ⊗ D) ◁ clasp A B ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (β_ D A₁).inv (β_ A B).hom,
          whisker_exchange (β_ D A₁).hom (clasp A B)]
        monoidal
    _ = 𝟙 _ ⊗≫ A₁ ◁ η_ D A ▷ B ⊗≫ (A₁ ⊗ D) ◁ (β_ A B).hom ⊗≫
        (𝟙 ((A₁ ⊗ D) ⊗ B) ⊗≫ (β_ D A₁).inv ▷ B ⊗≫ D ◁ clasp A₁ B ⊗≫ (β_ D A₁).hom ▷ B ⊗≫
          𝟙 ((A₁ ⊗ D) ⊗ B)) ▷ A ⊗≫ (A₁ ⊗ D) ◁ (β_ A B).inv ⊗≫ (A₁ ⊗ D) ◁ clasp A B ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (β_ D A₁).hom (β_ A B).inv]
        monoidal
    _ = 𝟙 _ ⊗≫ A₁ ◁ (η_ D A ▷ B ≫ (β_ (D ⊗ A) B).hom) ⊗≫ clasp A₁ B ▷ (D ⊗ A) ⊗≫
        A₁ ◁ (β_ (D ⊗ A) B).inv ⊗≫ (A₁ ⊗ D) ◁ clasp A B ⊗≫ 𝟙 _ := by
        rw [← braiding_conj, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ A₁ ◁ (β_ (𝟙_ C) B).hom ⊗≫ ((A₁ ⊗ B) ◁ η_ D A ≫ clasp A₁ B ▷ (D ⊗ A)) ⊗≫
        A₁ ◁ (β_ (D ⊗ A) B).inv ⊗≫ (A₁ ⊗ D) ◁ clasp A B ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left]
        monoidal
    _ = clasp A₁ B ⊗≫ A₁ ◁ (B ◁ η_ D A ≫ (β_ (D ⊗ A) B).inv) ⊗≫ (A₁ ⊗ D) ◁ clasp A B ⊗≫
          𝟙 _ := by
        rw [whisker_exchange, braiding_tensorUnit_left]
        monoidal
    _ = _ := by
        have h : B ◁ η_ D A ≫ (β_ (D ⊗ A) B).inv = (β_ (𝟙_ C) B).inv ≫ η_ D A ▷ B := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            BraidedCategory.braiding_naturality_left]
        rw [h, braiding_inv_tensorUnit_left]
        monoidal

/-- The inverse of the full twist of two objects round each other. -/
theorem inv_clasp (A B : C) : ((β_ B A).inv ≫ (β_ A B).inv) ≫ clasp A B = 𝟙 _ := by
  simp [clasp]

/-- A bundle that winds round a maximum slips off. -/
theorem clasp_evaluation (B : C) :
    𝟙 ((A ⊗ D) ⊗ B) ⊗≫ A ◁ clasp D B ⊗≫ ε_ D A ▷ B =
      𝟙 _ ⊗≫ A ◁ (β_ D B).hom ⊗≫ ((β_ B A).inv ≫ (β_ A B).inv) ▷ D ⊗≫ A ◁ (β_ D B).inv ⊗≫
        ε_ D A ▷ B := by
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ (β_ D B).hom ⊗≫ ((β_ B A).inv ≫ (β_ A B).inv) ▷ D ⊗≫
        A ◁ (β_ D B).inv ⊗≫ (ε_ D A ▷ B ≫ clasp (𝟙_ C) B) := by
        rw [clasp_unit]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ D B).hom ⊗≫ ((β_ B A).inv ≫ (β_ A B).inv) ▷ D ⊗≫
        A ◁ ((β_ D B).inv ≫ (β_ D B).hom) ⊗≫ clasp A B ▷ D ⊗≫ A ◁ (β_ D B).inv ⊗≫
          A ◁ clasp D B ⊗≫ ε_ D A ▷ B := by
        rw [clasp_naturality_left, clasp_tensor]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ D B).hom ⊗≫ (((β_ B A).inv ≫ (β_ A B).inv) ≫ clasp A B) ▷ D ⊗≫
        A ◁ (β_ D B).inv ⊗≫ A ◁ clasp D B ⊗≫ ε_ D A ▷ B := by
        rw [Iso.inv_hom_id]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((β_ D B).hom ≫ (β_ D B).inv) ⊗≫ A ◁ clasp D B ⊗≫ ε_ D A ▷ B := by
        rw [inv_clasp]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- The marked bundle winds the other way round an object when it winds round its dual. -/
theorem clasp_dual (B : C) :
    𝟙 (A ⊗ B) ⊗≫ A ◁ η_ D A ▷ B ⊗≫ A ◁ (β_ A D).inv ▷ B ⊗≫ (A ⊗ A) ◁ clasp D B ⊗≫
      A ◁ (β_ A D).hom ▷ B ⊗≫ ε_ D A ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) = (β_ B A).inv ≫ (β_ A B).inv := by
  calc _ = 𝟙 _ ⊗≫ A ◁ η_ D A ▷ B ⊗≫ A ◁ (𝟙 ((D ⊗ A) ⊗ B) ⊗≫ (β_ A D).inv ▷ B ⊗≫
        A ◁ clasp D B ⊗≫ (β_ A D).hom ▷ B ⊗≫ 𝟙 ((D ⊗ A) ⊗ B)) ⊗≫ ε_ D A ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ D A ▷ B ⊗≫ (A ⊗ D) ◁ (β_ A B).hom ⊗≫ A ◁ clasp D B ▷ A ⊗≫
        ((A ⊗ D) ◁ (β_ A B).inv ≫ ε_ D A ▷ (A ⊗ B)) ⊗≫ 𝟙 _ := by
        rw [← braiding_conj]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ D A ▷ B ⊗≫ (A ⊗ D) ◁ (β_ A B).hom ⊗≫
        (𝟙 ((A ⊗ D) ⊗ B) ⊗≫ A ◁ clasp D B ⊗≫ ε_ D A ▷ B) ▷ A ⊗≫ (β_ A B).inv := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ D A ▷ B ≫ (β_ (D ⊗ A) B).hom) ⊗≫
        ((β_ B A).inv ≫ (β_ A B).inv) ▷ (D ⊗ A) ⊗≫ A ◁ (β_ D B).inv ▷ A ⊗≫
        (ε_ D A ▷ (B ⊗ A) ≫ 𝟙_ C ◁ (β_ A B).inv) ⊗≫ 𝟙 _ := by
        rw [clasp_evaluation, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ (𝟙_ C) B).hom ⊗≫ ((A ⊗ B) ◁ η_ D A ≫
        ((β_ B A).inv ≫ (β_ A B).inv) ▷ (D ⊗ A)) ⊗≫ A ◁ (β_ (D ⊗ A) B).inv ⊗≫
        ε_ D A ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left, ← whisker_exchange,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = ((β_ B A).inv ≫ (β_ A B).inv) ⊗≫ A ◁ (B ◁ η_ D A ≫ (β_ (D ⊗ A) B).inv) ⊗≫
        ε_ D A ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, braiding_tensorUnit_left]
        monoidal
    _ = ((β_ B A).inv ≫ (β_ A B).inv) ⊗≫ (A ◁ η_ D A ⊗≫ ε_ D A ▷ A) ▷ B ⊗≫ 𝟙 _ := by
        have h : B ◁ η_ D A ≫ (β_ (D ⊗ A) B).inv = (β_ (𝟙_ C) B).inv ≫ η_ D A ▷ B := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            BraidedCategory.braiding_naturality_left]
        rw [h, braiding_inv_tensorUnit_left]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

end Dual

/-- Linked families are composed. -/
theorem IsLinked.comp [LeftRigidCategory C] {L M P : C} {Φ : ∀ B : C, L ⊗ B ⟶ M ⊗ B}
    {Ψ : ∀ B : C, M ⊗ B ⟶ P ⊗ B} (hΦ : IsLinked Φ) (hΨ : IsLinked Ψ) :
    IsLinked fun B => Φ B ≫ Ψ B := by
  obtain ⟨N₁, A₁, u₁, v₁, h₁⟩ := hΦ
  obtain ⟨N₂, A, u₂, v₂, h₂⟩ := hΨ
  let D : C := ᘁA
  refine ⟨N₁ ⊗ D, A₁ ⊗ A, u₁ ⊗≫ N₁ ◁ (A₁ ◁ η_ D A ⊗≫ (β_ D A₁).inv ▷ A) ⊗≫ 𝟙 _,
    𝟙 _ ⊗≫ N₁ ◁ (β_ D A₁).hom ▷ A ⊗≫ (v₁ ≫ u₂) ▷ (D ⊗ A) ⊗≫ N₂ ◁ ε_ D A ▷ A ⊗≫ v₂,
    fun B => ?_⟩
  change Φ B ≫ Ψ B = _
  rw [h₁, h₂, clasp_pulled (A := A) (D := D)]
  calc _ = u₁ ▷ B ⊗≫ N₁ ◁ clasp A₁ B ⊗≫ ((v₁ ≫ u₂) ▷ B ⊗≫ (N₂ ⊗ A) ◁ η_ D A ▷ B) ⊗≫
        (N₂ ⊗ (A ⊗ D)) ◁ clasp A B ⊗≫ N₂ ◁ ε_ D A ▷ (A ⊗ B) ⊗≫ v₂ ▷ B := by monoidal
    _ = u₁ ▷ B ⊗≫ N₁ ◁ clasp A₁ B ⊗≫ ((v₁ ≫ u₂) ▷ (𝟙_ C ⊗ B) ≫ (N₂ ⊗ A) ◁ η_ D A ▷ B) ⊗≫
        (N₂ ⊗ (A ⊗ D)) ◁ clasp A B ⊗≫ N₂ ◁ ε_ D A ▷ (A ⊗ B) ⊗≫ v₂ ▷ B := by monoidal
    _ = u₁ ▷ B ⊗≫ N₁ ◁ clasp A₁ B ⊗≫ (N₁ ⊗ A₁) ◁ η_ D A ▷ B ⊗≫
        ((v₁ ≫ u₂) ▷ ((D ⊗ A) ⊗ B) ≫ (N₂ ⊗ A) ◁ (𝟙 _ ⊗≫ D ◁ clasp A B)) ⊗≫
          N₂ ◁ ε_ D A ▷ (A ⊗ B) ⊗≫ v₂ ▷ B := by
        rw [← whisker_exchange]
        monoidal
    _ = u₁ ▷ B ⊗≫ N₁ ◁ (clasp A₁ B ⊗≫ A₁ ◁ η_ D A ▷ B ⊗≫ (A₁ ⊗ D) ◁ clasp A B) ⊗≫
        (v₁ ≫ u₂) ▷ (D ⊗ (A ⊗ B)) ⊗≫ N₂ ◁ ε_ D A ▷ (A ⊗ B) ⊗≫ v₂ ▷ B := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [clasp_comp_clasp]
        monoidal

/-- The marked bundle winds the other way round an object. -/
theorem isLinked_clasp_inv [LeftRigidCategory C] (N A : C) :
    IsLinked fun B =>
      (α_ N A B).hom ≫ N ◁ ((β_ B A).inv ≫ (β_ A B).inv) ≫ (α_ N A B).inv := by
  refine ⟨N ⊗ (A ⊗ A), ᘁA, 𝟙 _ ⊗≫ N ◁ A ◁ (η_ (ᘁA) A ≫ (β_ A (ᘁA)).inv) ⊗≫ 𝟙 _,
    𝟙 _ ⊗≫ N ◁ A ◁ (β_ A (ᘁA)).hom ⊗≫ N ◁ ε_ (ᘁA) A ▷ A ⊗≫ 𝟙 _, fun B => ?_⟩
  change _ ≫ N ◁ ((β_ B A).inv ≫ (β_ A B).inv) ≫ _ = _
  rw [← clasp_dual (D := ᘁA)]
  monoidal

section Trace

variable {X Y : C} [ExactPairing X Y] [ExactPairing Y X]

/-- A loop beside a bundle passes to its left. -/
theorem rightPartialTrace_eq {B B' : C} (G : B ⊗ X ⟶ B' ⊗ X) :
    rightPartialTrace X Y G = 𝟙 B ⊗≫ η_ X Y ▷ B ⊗≫ X ◁ (β_ Y B).hom ⊗≫
      ((β_ X B).hom ≫ G ≫ (β_ X B').inv) ▷ Y ⊗≫ X ◁ (β_ Y B').inv ⊗≫ ε_ Y X ▷ B' ⊗≫ 𝟙 B' := by
  have h₁ : B ◁ η_ X Y = (β_ (𝟙_ C) B).inv ≫ η_ X Y ▷ B ≫ (β_ (X ⊗ Y) B).hom := by
    rw [BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]
  have h₂ : B' ◁ ε_ Y X = (β_ (X ⊗ Y) B').inv ≫ ε_ Y X ▷ B' ≫ (β_ (𝟙_ C) B').hom := by
    rw [BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]
  rw [rightPartialTrace, h₁, h₂, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_left_inv, braiding_inv_tensorUnit_left,
    braiding_tensorUnit_left]
  monoidal

/-- A loop round a bundle, moved to its left. -/
theorem rightPartialTrace_conj {B : C} (F : X ⊗ B ⟶ X ⊗ B) :
    rightPartialTrace X Y ((β_ X B).inv ≫ F ≫ (β_ X B).hom) =
      𝟙 B ⊗≫ (η_ X Y ≫ (β_ Y X).inv) ▷ B ⊗≫ Y ◁ F ⊗≫ ((β_ Y X).hom ≫ ε_ Y X) ▷ B ⊗≫ 𝟙 B := by
  rw [rightPartialTrace_eq]
  calc _ = 𝟙 B ⊗≫ η_ X Y ▷ B ⊗≫ (𝟙 ((X ⊗ Y) ⊗ B) ⊗≫ X ◁ (β_ Y B).hom ⊗≫ F ▷ Y ⊗≫
        X ◁ (β_ Y B).inv ⊗≫ 𝟙 ((X ⊗ Y) ⊗ B)) ⊗≫ ε_ Y X ▷ B ⊗≫ 𝟙 B := by
        simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
        monoidal
    _ = _ := by
        rw [braiding_conj]
        monoidal

/-- Loops round the marked bundle, each of which carries a linked family. -/
theorem isLinked_rightPartialTrace [LeftRigidCategory C] (L : C) {F : ∀ B : C, X ⊗ B ⟶ X ⊗ B}
    (hF : IsLinked fun B => (α_ (L ⊗ Y) X B).hom ≫ (L ⊗ Y) ◁ F B ≫ (α_ (L ⊗ Y) X B).inv) :
    IsLinked fun B => L ◁ rightPartialTrace X Y ((β_ X B).inv ≫ F B ≫ (β_ X B).hom) := by
  refine (((isLinked_whiskerRight (𝟙 L ⊗≫ L ◁ (η_ X Y ≫ (β_ Y X).inv) ⊗≫ 𝟙 ((L ⊗ Y) ⊗ X))).comp
    hF).comp (isLinked_whiskerRight (𝟙 ((L ⊗ Y) ⊗ X) ⊗≫ L ◁ ((β_ Y X).hom ≫ ε_ Y X) ⊗≫ 𝟙 L))).congr
      fun B => ?_
  rw [rightPartialTrace_conj]
  monoidal

end Trace

end CategoryTheory.LinkedFamily
