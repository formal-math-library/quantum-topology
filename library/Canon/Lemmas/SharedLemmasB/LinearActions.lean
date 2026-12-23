/-
Two pairs of notions of linearity: for bicategories, and for actions of monoidal categories.
-/
import Canon.Bicategory.Preadditive
import Canon.CategoryTheory.Bicategory.Linear.LocallyAdditive
import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.TensorCat.ModuleCategory

/-!
# Additive and linear bicategories, linear actions

A locally additive 2-category over a field is a locally preadditive bicategory with more: its
spaces of 2-morphisms have finite dimension, the whiskerings respect scalars, and its categories
of 1-morphisms have zero objects and direct sums.  Over the rational numbers the scalars take
care of themselves.  For an action of a linear monoidal category on a linear category there are
two classes that say that it is bilinear; they agree.

## Main results

* `SharedLemmasB.LinearActions.locallyAdditive_iff`: what a locally additive 2-category has beyond a
  locally preadditive bicategory.
* `SharedLemmasB.LinearActions.locallyAdditive_rat_iff`: over the rational numbers, a locally
  preadditive bicategory whose categories of 1-morphisms are additive with spaces of morphisms of
  finite dimension is the same as a locally additive 2-category.
* `SharedLemmasB.LinearActions.actionLinear_iff`: the two classes of linear actions agree.
-/

namespace SharedLemmasB.LinearActions

open CategoryTheory Bicategory Limits

universe w w' v u v₁ u₁ v₂ u₂

/-- A linear 2-category is locally additive exactly when it is locally preadditive, its spaces
of 2-morphisms have finite dimension, whiskering on either side respects scalars, and its
categories of 1-morphisms have zero objects and binary direct sums. -/
theorem locallyAdditive_iff (k : Type w) [Field k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] :
    LocallyAdditive k B ↔ LocallyPreadditive B ∧
      (∀ a b : B, Linear.HomFinite k (a ⟶ b)) ∧
      (∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h), f ◁ (r • η) = r • f ◁ η) ∧
      (∀ {a b c : B} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c), (r • η) ▷ h = r • η ▷ h) ∧
      ∀ a b : B, HasZeroObject (a ⟶ b) ∧ HasBinaryBiproducts (a ⟶ b) :=
  ⟨fun h ↦ ⟨⟨h.whiskerLeft_add, h.add_whiskerRight⟩, h.homFinite, h.whiskerLeft_smul,
      h.smul_whiskerRight, fun a b ↦ ⟨h.hasZeroObject_hom a b, h.hasBinaryBiproducts_hom a b⟩⟩,
    fun ⟨h, hf, hl, hr, hs⟩ ↦
      { homFinite := hf
        whiskerLeft_add := h.whiskerLeft_add
        whiskerLeft_smul := hl
        add_whiskerRight := h.add_whiskerRight
        smul_whiskerRight := hr
        hasZeroObject_hom a b := (hs a b).1
        hasBinaryBiproducts_hom a b := (hs a b).2 }⟩

/-- Over the rational numbers, a bicategory is a locally additive 2-category exactly when it is
locally preadditive, with spaces of 2-morphisms of finite dimension and categories of
1-morphisms that have zero objects and binary direct sums: an additive map of rational vector
spaces is linear. -/
theorem locallyAdditive_rat_iff (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℚ (a ⟶ b)] :
    LocallyAdditive ℚ B ↔ LocallyPreadditive B ∧
      (∀ a b : B, Linear.HomFinite ℚ (a ⟶ b)) ∧
      ∀ a b : B, HasZeroObject (a ⟶ b) ∧ HasBinaryBiproducts (a ⟶ b) := by
  rw [locallyAdditive_iff]
  refine ⟨fun ⟨h, hf, _, _, hs⟩ ↦ ⟨h, hf, hs⟩, fun ⟨h, hf, hs⟩ ↦ ⟨h, hf, ?_, ?_, hs⟩⟩
  · intro a b c f g g' r η
    exact map_rat_smul (AddMonoidHom.mk' (fun η : g ⟶ g' ↦ f ◁ η) (h.whiskerLeft_add f)) r η
  · intro a b c f f' r η g
    exact map_rat_smul (AddMonoidHom.mk' (fun η : f ⟶ f' ↦ η ▷ g)
      fun η θ ↦ h.add_whiskerRight η θ g) r η

/-- For a linear monoidal category whose tensor product is bilinear, the two classes of actions
on a linear category that are bilinear on morphisms agree. -/
theorem actionLinear_iff (k : Type w) [CommRing k] (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalCategory.MonoidalLeftAction A M] :
    TensorCat.ActionLinear k A M ↔ IsLinearLeftAction k A M :=
  ⟨fun h ↦ ⟨h.add_actionHomLeft, h.smul_actionHomLeft, h.actionHomRight_add,
      h.actionHomRight_smul⟩,
    fun h ↦ ⟨h.add_actionHomLeft, h.actionHomRight_add, h.smul_actionHomLeft,
      h.actionHomRight_smul⟩⟩

end SharedLemmasB.LinearActions
