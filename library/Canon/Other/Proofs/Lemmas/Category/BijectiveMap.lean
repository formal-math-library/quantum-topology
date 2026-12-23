import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# When a functor is bijective on morphisms

A monoidal functor is bijective on morphisms into an object with a dual as soon as it is so on
morphisms into the unit out of the products with that dual. An additive functor is bijective on
morphisms between two objects as soon as it is so between summands which decompose their
identities.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section Pairing

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Morphisms into an object with a dual are morphisms into the unit out of the product with the
dual. -/
theorem bijective_whiskerLeft_evaluation (d X X' : C) [ExactPairing X X'] :
    Function.Bijective fun f : d ⟶ X ↦ X' ◁ f ≫ ε_ X X' := by
  let e := ((tensorLeftHomEquiv d X X' (𝟙_ C)).symm).bijective.comp
    ((Iso.homCongr (Iso.refl d) (ρ_ X).symm).bijective)
  convert e using 1
  funext f
  simp [tensorLeftHomEquiv]
  monoidal

/-- A monoidal functor that is bijective on morphisms into the unit out of `X' ⊗ d` is bijective
on morphisms from `d` to `X`, if `X'` is dual to `X`. -/
theorem bijective_map_of_exactPairing (F : C ⥤ D) [F.Monoidal] (d X X' : C) [ExactPairing X X']
    (h : Function.Bijective fun g : X' ⊗ d ⟶ 𝟙_ C ↦ F.map g) :
    Function.Bijective fun f : d ⟶ X ↦ F.map f := by
  let := mapExactPairing F X X'
  have key : ∀ f : d ⟶ X, F.map (X' ◁ f ≫ ε_ X X') ≫ η F =
      δ F X' d ≫ F.obj X' ◁ F.map f ≫ ε_ (F.obj X) (F.obj X') := fun f ↦ by
    change _ = δ F X' d ≫ F.obj X' ◁ F.map f ≫ μ F X' X ≫ F.map (ε_ X X') ≫ η F
    simp
  refine ⟨fun f f' e ↦ (bijective_whiskerLeft_evaluation d X X').1 (h.1 ?_), fun t ↦ ?_⟩
  · change F.map f = F.map f' at e
    exact (cancel_mono (η F)).1 (by rw [key, key, e])
  · obtain ⟨g, hg⟩ := h.2 (δ F X' d ≫ F.obj X' ◁ t ≫ ε_ (F.obj X) (F.obj X') ≫ ε F)
    obtain ⟨f, rfl⟩ := (bijective_whiskerLeft_evaluation d X X').2 g
    refine ⟨f, (bijective_whiskerLeft_evaluation _ (F.obj X) (F.obj X')).1 ?_⟩
    change F.obj X' ◁ F.map f ≫ ε_ _ _ = F.obj X' ◁ t ≫ ε_ _ _
    rw [← cancel_epi (δ F X' d), ← key]
    change F.map _ = _ at hg
    rw [hg]
    simp

end Pairing

/-- Being bijective on morphisms is invariant under isomorphisms of the two objects. -/
theorem bijective_map_of_iso (F : C ⥤ D) {d d₀ d' d₀' : C} (e : d ≅ d₀) (e' : d' ≅ d₀')
    (h : Function.Bijective fun f : d₀ ⟶ d₀' ↦ F.map f) :
    Function.Bijective fun f : d ⟶ d' ↦ F.map f := by
  convert ((Iso.homCongr (F.mapIso e) (F.mapIso e')).symm.bijective.comp h).comp
    (Iso.homCongr e e').bijective using 1
  funext f
  simp

/-- An additive functor is bijective on morphisms between two objects whose identities decompose
through objects between which it is. -/
theorem bijective_map_of_decomposition [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {d d' : C} {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → C} {x' : ι' → C}
    (a : ∀ i, d ⟶ x i) (b : ∀ i, x i ⟶ d) (hab : ∑ i, a i ≫ b i = 𝟙 d)
    (a' : ∀ j, d' ⟶ x' j) (b' : ∀ j, x' j ⟶ d') (hab' : ∑ j, a' j ≫ b' j = 𝟙 d')
    (h : ∀ i j, Function.Bijective fun g : x i ⟶ x' j ↦ F.map g) :
    Function.Bijective fun f : d ⟶ d' ↦ F.map f := by
  have hr : ∀ f : d ⟶ d', f = ∑ i, ∑ j, a i ≫ (b i ≫ f ≫ a' j) ≫ b' j := fun f ↦ by
    simp only [Category.assoc, ← Preadditive.comp_sum, hab', Category.comp_id]
    simp only [← Category.assoc, ← Preadditive.sum_comp, hab, Category.id_comp]
  refine ⟨fun f f' e ↦ ?_, fun t ↦ ?_⟩
  · change F.map f = F.map f' at e
    rw [hr f, hr f']
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (a i ≫ · ≫ b' j) ((h i j).1 (by simp [e]))
  · choose g hg using fun i j ↦ (h i j).2 (F.map (b i) ≫ t ≫ F.map (a' j))
    refine ⟨∑ i, ∑ j, a i ≫ g i j ≫ b' j, ?_⟩
    simp only [Functor.map_sum, Functor.map_comp]
    simp only [hg, Category.assoc]
    simp only [← Functor.map_comp, ← Functor.map_sum, ← Preadditive.comp_sum, hab',
      F.map_id, Category.comp_id]
    simp only [← Functor.map_comp_assoc, ← Preadditive.sum_comp, ← Functor.map_sum, hab,
      F.map_id, Category.id_comp]

end Canon
