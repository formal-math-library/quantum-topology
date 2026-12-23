/-
The laws of a comparison isomorphism of actions, solved for its inverse.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Comparison isomorphisms of actions and their inverses

An action of a monoidal category on a category is often known through comparison
isomorphisms `p ⊙ₗ u ≅ a` with objects built in another way, whose compatibility with the
associativity and unit isomorphisms of the action is stated for the isomorphisms themselves.
The structures `TensorCat.LeftLinearOver` and `TensorCat.RightLinearOver` ask the same
compatibility of the inverse isomorphisms `a ≅ p ⊙ₗ u`. This file turns the first form into
the second, for left and for right actions, and does the same for the unit isomorphisms of
an action.

* `TensorCat.comp_inv_eq_inv_comp`: naturality;
* `TensorCat.leftComparison_inv_associativity`, `TensorCat.leftComparison_inv_unitality`,
  `TensorCat.rightComparison_inv_associativity`, `TensorCat.rightComparison_inv_unitality`:
  associativity and unitality;
* `TensorCat.leftUnitIso_inv_associativity`, `TensorCat.rightUnitIso_inv_associativity`: the
  unit isomorphism of an action, applied twice, against the associativity isomorphism at two
  unit objects;
* `TensorCat.leftComparison_inv_rightUnitIso`, `TensorCat.rightComparison_inv_leftUnitIso`:
  in a bimodule category, a comparison isomorphism of one action against the unit
  isomorphism of the other.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

section Action

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {D : Type u₂} [Category.{v₂} D]

/-- A commutative square whose parallel sides are isomorphisms gives the commutative square
of the inverses. -/
theorem comp_inv_eq_inv_comp {x y x' y' : D} (e : x ≅ y) (e' : x' ≅ y') {a : x ⟶ x'}
    {b : y ⟶ y'} (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The associativity law of comparison isomorphisms `p ⊙ₗ u ≅ a` of a left action, solved
for the inverses. -/
theorem leftComparison_inv_associativity [MonoidalLeftAction A D] {p p' q : A}
    (m : p ⊗ p' ⟶ q) (d : q ⟶ p ⊗ p') (hd : d ≫ m = 𝟙 q) {u a b c : D} (e₁₂ : q ⊙ₗ u ≅ a)
    (e' : p' ⊙ₗ u ≅ b) (e : p ⊙ₗ b ≅ c) (s : a ⟶ c)
    (h : (αₗ p p' u).hom ≫ p ⊴ₗ e'.hom ≫ e.hom = m ⊵ₗ u ≫ e₁₂.hom ≫ s) :
    e₁₂.inv ≫ d ⊵ₗ u ≫ (αₗ p p' u).hom = s ≫ e.inv ≫ p ⊴ₗ e'.inv := by
  have h' : (αₗ p p' u).hom = m ⊵ₗ u ≫ e₁₂.hom ≫ s ≫ e.inv ≫ p ⊴ₗ e'.inv := by
    rw [← cancel_mono (p ⊴ₗ e'.hom ≫ e.hom)]
    simp only [Category.assoc]
    rw [h, ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rw [h', ← MonoidalLeftAction.comp_actionHomLeft_assoc, hd,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The unit law of a comparison isomorphism `q ⊙ₗ u ≅ a` of a left action, solved for the
inverse. -/
theorem leftComparison_inv_unitality [MonoidalLeftAction A D] {q : A} (m : 𝟙_ A ⟶ q)
    (d : q ⟶ 𝟙_ A) (hd : d ≫ m = 𝟙 q) {u a : D} (e : q ⊙ₗ u ≅ a) (s : a ⟶ u)
    (h : (λₗ u).hom = m ⊵ₗ u ≫ e.hom ≫ s) : e.inv ≫ d ⊵ₗ u ≫ (λₗ u).hom = s := by
  rw [h, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hd,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The associativity law of comparison isomorphisms `u ⊙ᵣ p ≅ a` of a right action, solved
for the inverses. -/
theorem rightComparison_inv_associativity [MonoidalRightAction A D] {p p' q : A}
    (m : p ⊗ p' ⟶ q) (d : q ⟶ p ⊗ p') (hd : d ≫ m = 𝟙 q) {u a b c : D} (e₁₂ : u ⊙ᵣ q ≅ a)
    (e : u ⊙ᵣ p ≅ b) (e' : b ⊙ᵣ p' ≅ c) (s : a ⟶ c)
    (h : (αᵣ u p p').hom ≫ e.hom ⊵ᵣ p' ≫ e'.hom = u ⊴ᵣ m ≫ e₁₂.hom ≫ s) :
    e₁₂.inv ≫ u ⊴ᵣ d ≫ (αᵣ u p p').hom = s ≫ e'.inv ≫ e.inv ⊵ᵣ p' := by
  have h' : (αᵣ u p p').hom = u ⊴ᵣ m ≫ e₁₂.hom ≫ s ≫ e'.inv ≫ e.inv ⊵ᵣ p' := by
    rw [← cancel_mono (e.hom ⊵ᵣ p' ≫ e'.hom)]
    simp only [Category.assoc]
    rw [h, ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rw [h', ← MonoidalRightAction.actionHomRight_comp_assoc, hd,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The unit law of a comparison isomorphism `u ⊙ᵣ q ≅ a` of a right action, solved for the
inverse. -/
theorem rightComparison_inv_unitality [MonoidalRightAction A D] {q : A} (m : 𝟙_ A ⟶ q)
    (d : q ⟶ 𝟙_ A) (hd : d ≫ m = 𝟙 q) {u a : D} (e : u ⊙ᵣ q ≅ a) (s : a ⟶ u)
    (h : (ρᵣ u).hom = u ⊴ᵣ m ≫ e.hom ≫ s) : e.inv ≫ u ⊴ᵣ d ≫ (ρᵣ u).hom = s := by
  rw [h, ← MonoidalRightAction.actionHomRight_comp_assoc, hd,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The inverse of the unit isomorphism of a left action, applied twice, is its inverse
followed by the associativity isomorphism at two unit objects. -/
theorem leftUnitIso_inv_associativity [MonoidalLeftAction A D] (u : D) :
    (λₗ u).inv ≫ (λ_ (𝟙_ A)).inv ⊵ₗ u ≫ (αₗ (𝟙_ A) (𝟙_ A) u).hom =
      𝟙 u ≫ (λₗ u).inv ≫ 𝟙_ A ⊴ₗ (λₗ u).inv := by
  have h := MonoidalLeftAction.rightUnitor_actionHom (𝟙_ A) u
  rw [← unitors_equal] at h
  rw [Category.id_comp, ← cancel_mono (𝟙_ A ⊴ₗ (λₗ u).hom)]
  simp only [Category.assoc]
  rw [← h, ← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalLeftAction.id_actionHomLeft, Category.comp_id,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The inverse of the unit isomorphism of a right action, applied twice, is its inverse
followed by the associativity isomorphism at two unit objects. -/
theorem rightUnitIso_inv_associativity [MonoidalRightAction A D] (u : D) :
    (ρᵣ u).inv ≫ u ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ (αᵣ u (𝟙_ A) (𝟙_ A)).hom =
      𝟙 u ≫ (ρᵣ u).inv ≫ (ρᵣ u).inv ⊵ᵣ 𝟙_ A := by
  have h := MonoidalRightAction.actionHom_leftUnitor (𝟙_ A) u
  rw [Category.id_comp, ← cancel_mono ((ρᵣ u).hom ⊵ᵣ 𝟙_ A)]
  simp only [Category.assoc]
  rw [← h, ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
    MonoidalRightAction.actionHomRight_id, Category.comp_id,
    ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]

end Action

section Bimodule

universe v u

variable {A B D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} D] [MonoidalLeftAction A D] [MonoidalRightAction B D]
  [BimoduleCategory A B D]

/-- In a bimodule category, the inverse of a comparison isomorphism `p ⊙ₗ u ≅ a` of the left
action commutes with the inverse of the unit isomorphism of the right action, up to the
middle associator. -/
theorem leftComparison_inv_rightUnitIso (p : A) {u a : D} (e : p ⊙ₗ u ≅ a) :
    𝟙 a ≫ e.inv ≫ p ⊴ₗ (ρᵣ u).inv =
      (ρᵣ a).inv ≫ e.inv ⊵ᵣ 𝟙_ B ≫ (BimoduleCategory.middleAssocIso p u (𝟙_ B)).hom := by
  have t := BimoduleCategory.triangle_right (D := B) p u
  rw [Category.id_comp, MonoidalRightAction.actionUnitIso_inv_naturality_assoc,
    ← cancel_mono (p ⊴ₗ (ρᵣ u).hom)]
  simp only [Category.assoc]
  rw [t, Iso.inv_hom_id, Category.comp_id, ← MonoidalLeftAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- In a bimodule category, the inverse of a comparison isomorphism `u ⊙ᵣ p ≅ a` of the
right action commutes with the inverse of the unit isomorphism of the left action, up to the
middle associator. -/
theorem rightComparison_inv_leftUnitIso (p : B) {u a : D} (e : u ⊙ᵣ p ≅ a) :
    𝟙 a ≫ (λₗ a).inv ≫ 𝟙_ A ⊴ₗ e.inv =
      e.inv ≫ (λₗ u).inv ⊵ᵣ p ≫ (BimoduleCategory.middleAssocIso (𝟙_ A) u p).hom := by
  have t := BimoduleCategory.triangle_left (C := A) u p
  rw [Category.id_comp, MonoidalLeftAction.actionUnitIso_inv_naturality,
    ← cancel_mono (λₗ (u ⊙ᵣ p)).hom]
  simp only [Category.assoc]
  rw [t, Iso.inv_hom_id, Category.comp_id, ← MonoidalRightAction.comp_actionHomLeft,
    Iso.inv_hom_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]

end Bimodule

end TensorCat
