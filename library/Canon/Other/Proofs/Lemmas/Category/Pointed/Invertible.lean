import Canon.Other.Proofs.Category.Fusion.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensoring with invertible objects

Tensoring with an invertible object is an autoequivalence, so it preserves simple objects. In a
rigid category tensoring with any object preserves jointly epimorphic families.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring on the left with an invertible object is an equivalence. -/
theorem IsInvertibleObject.isEquivalence_tensorLeft {X : C} (h : IsInvertibleObject X) :
    (tensorLeft X).IsEquivalence := by
  obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := h
  let E : C ≌ C := .mk (tensorLeft X) (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso e'.symm ≪≫ tensorLeftTensor Y X)
    ((tensorLeftTensor X Y).symm ≪≫ (tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C)
  exact inferInstanceAs E.functor.IsEquivalence

theorem IsInvertibleObject.whiskerLeft_injective {X A B : C} (h : IsInvertibleObject X)
    {f g : A ⟶ B} (hfg : X ◁ f = X ◁ g) : f = g := by
  have := h.isEquivalence_tensorLeft
  exact (tensorLeft X).map_injective hfg

theorem IsInvertibleObject.exists_whiskerLeft_eq {X A B : C} (h : IsInvertibleObject X)
    (f : X ⊗ A ⟶ X ⊗ B) : ∃ g : A ⟶ B, X ◁ g = f := by
  have := h.isEquivalence_tensorLeft
  exact (tensorLeft X).map_surjective f

/-- An object can be cancelled on the left if it is invertible. -/
theorem IsInvertibleObject.nonempty_iso_of_tensor_iso {X A B : C} (h : IsInvertibleObject X)
    (e : X ⊗ A ≅ X ⊗ B) : Nonempty (A ≅ B) := by
  have := h.isEquivalence_tensorLeft
  exact ⟨(tensorLeft X).preimageIso e⟩

/-- The tensor product of an invertible object with a simple object is simple. -/
theorem IsInvertibleObject.simple_tensor [HasZeroMorphisms C] {X : C} (h : IsInvertibleObject X)
    (Y : C) [Simple Y] : Simple (X ⊗ Y) := by
  have := h.isEquivalence_tensorLeft
  exact simple_obj (tensorLeft X) Y

/-- The tensor product of a simple object with an invertible one is simple. -/
theorem IsInvertibleObject.simple_tensor_right [HasZeroMorphisms C] {X : C}
    (h : IsInvertibleObject X) (Y : C) [Simple Y] : Simple (Y ⊗ X) := by
  obtain ⟨Z, ⟨e⟩, ⟨e'⟩⟩ := h
  let E : C ≌ C := .mk (tensorRight X) (tensorRight Z)
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e.symm ≪≫ tensorRightTensor X Z)
    ((tensorRightTensor Z X).symm ≪≫ (tensoringRight C).mapIso e' ≪≫ rightUnitorNatIso C)
  exact simple_obj E.functor Y

/-- A family of sets of morphisms into `X` is jointly epimorphic. -/
def IsJointlyEpi {ι : Type*} {L : ι → C} {X : C} (S : ∀ i, Set (L i ⟶ X)) : Prop :=
  ∀ ⦃Y : C⦄ (a b : X ⟶ Y), (∀ i, ∀ v ∈ S i, v ≫ a = v ≫ b) → a = b

theorem IsJointlyEpi.whiskerLeft [RigidCategory C] {ι : Type*} {L : ι → C} {X : C}
    {S : ∀ i, Set (L i ⟶ X)}
    (hS : IsJointlyEpi S) (W : C) {Y : C} {a b : W ⊗ X ⟶ Y}
    (h : ∀ i, ∀ v ∈ S i, W ◁ v ≫ a = W ◁ v ≫ b) : a = b := by
  refine ((tensorLeftAdjunction (ᘁW) W).homEquiv X Y).injective (hS _ _ fun Z v hv => ?_)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h Z v hv)

theorem IsJointlyEpi.whiskerRight [RigidCategory C] {ι : Type*} {L : ι → C} {X : C}
    {S : ∀ i, Set (L i ⟶ X)}
    (hS : IsJointlyEpi S) (W : C) {Y : C} {a b : X ⊗ W ⟶ Y}
    (h : ∀ i, ∀ v ∈ S i, v ▷ W ≫ a = v ▷ W ≫ b) : a = b := by
  refine ((tensorRightAdjunction W Wᘁ).homEquiv X Y).injective (hS _ _ fun Z v hv => ?_)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h Z v hv)

end Canon
