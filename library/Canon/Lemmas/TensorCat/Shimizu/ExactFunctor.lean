/-
Exactness, fullness and the image of a functor out of the Deligne square: general facts.
-/
import Canon.Lemmas.TensorCat.Shimizu.ImageClosed
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject

/-!
# Functors determined on generating objects

* `TensorCat.preservesFiniteLimits_of_comp_reflectsIsomorphisms`: left exactness of a functor can
  be tested after a left exact functor reflecting isomorphisms.
* `TensorCat.isArtinianObject_of_map`: an object is Artinian if its image under a faithful functor
  that preserves monomorphisms and reflects isomorphisms is.
* `TensorCat.full_of_generators`: an exact faithful additive functor is full when it is full
  between objects of a class such that every object is a quotient and a subobject of such objects.
-/

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

variable {P : Type u₁} [Category.{v₁} P] {E : Type u₂} [Category.{v₂} E]
  {D : Type u₃} [Category.{v₃} D]

/-- A functor is left exact if its composite with a left exact functor reflecting isomorphisms
is. -/
theorem preservesFiniteLimits_of_comp_reflectsIsomorphisms (G : P ⥤ E) (U : E ⥤ D)
    [HasFiniteLimits E] [PreservesFiniteLimits U] [U.ReflectsIsomorphisms]
    [PreservesFiniteLimits (G ⋙ U)] : PreservesFiniteLimits G :=
  ⟨fun J _ _ =>
    have : ReflectsLimitsOfShape J U := reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves G U⟩

/-- An object is Artinian if its image under a functor that preserves monomorphisms and reflects
isomorphisms is. -/
theorem isArtinianObject_of_map (U : E ⥤ D) [U.PreservesMonomorphisms]
    [U.ReflectsIsomorphisms] (X : E) [IsArtinianObject (U.obj X)] : IsArtinianObject X := by
  let φ : Subobject X → Subobject (U.obj X) := fun S => Subobject.mk (U.map S.arrow)
  have hmono : ∀ S T : Subobject X, S ≤ T → φ S ≤ φ T := fun S T h =>
    Subobject.mk_le_mk_of_comm (U.map (Subobject.ofLE S T h))
      (by rw [← U.map_comp, Subobject.ofLE_arrow])
  have hφ : StrictMono φ := fun S T h => by
    refine lt_of_le_of_ne (hmono S T h.le) fun heq => h.ne ?_
    have he : U.map (Subobject.ofLE S T h.le) =
        (Subobject.isoOfMkEqMk _ _ heq).hom := by
      rw [← cancel_mono (U.map T.arrow)]
      simp [← U.map_comp, Subobject.isoOfMkEqMk]
    have : IsIso (U.map (Subobject.ofLE S T h.le)) := by rw [he]; infer_instance
    have : IsIso (Subobject.ofLE S T h.le) := isIso_of_reflects_iso _ U
    exact le_antisymm h.le (Subobject.le_of_comm (inv (Subobject.ofLE S T h.le)) (by
      rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow]))
  have : WellFoundedLT (Subobject (U.obj X)) := inferInstance
  exact ⟨⟨Subrelation.wf (fun {a b} h => hφ h) (InvImage.wf φ wellFounded_lt)⟩⟩

/-- An exact faithful additive functor between abelian categories that is full between the
objects of a class of which every object is a quotient and a subobject is full. -/
theorem full_of_generators [Abelian P] [Preadditive E] (G : P ⥤ E) [G.Additive] [G.Faithful]
    [G.PreservesMonomorphisms] [G.PreservesEpimorphisms] (S : P → Prop)
    (hepi : ∀ A : P, ∃ (X : P) (π : X ⟶ A), S X ∧ Epi π)
    (hmono : ∀ A : P, ∃ (X : P) (ι : A ⟶ X), S X ∧ Mono ι)
    (hfull : ∀ X Y : P, S X → S Y → ∀ f : G.obj X ⟶ G.obj Y, ∃ g : X ⟶ Y, G.map g = f) :
    G.Full where
  map_surjective {A B} f := by
    obtain ⟨X, π, hX, hπ⟩ := hepi A
    obtain ⟨Y, ι, hY, hι⟩ := hmono B
    obtain ⟨g, hg⟩ := hfull X Y hX hY (G.map π ≫ f ≫ G.map ι)
    have h₁ : kernel.ι π ≫ g = 0 := G.map_injective (by
      rw [G.map_comp, hg, G.map_zero, ← Category.assoc, ← G.map_comp, kernel.condition,
        G.map_zero, zero_comp])
    let g₁ : A ⟶ Y := (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).desc
      (CokernelCofork.ofπ g h₁)
    have hg₁ : π ≫ g₁ = g :=
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).fac (CokernelCofork.ofπ g h₁)
        WalkingParallelPair.one
    have hG₁ : G.map g₁ = f ≫ G.map ι := by
      rw [← cancel_epi (G.map π), ← G.map_comp, hg₁, hg]
    have h₂ : g₁ ≫ cokernel.π ι = 0 := G.map_injective (by
      rw [G.map_comp, hG₁, G.map_zero, Category.assoc, ← G.map_comp, cokernel.condition,
        G.map_zero, comp_zero])
    let g₂ : A ⟶ B := (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel ι)).lift
      (KernelFork.ofι g₁ h₂)
    have hg₂ : g₂ ≫ ι = g₁ :=
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel ι)).fac (KernelFork.ofι g₁ h₂)
        WalkingParallelPair.zero
    exact ⟨g₂, by rw [← cancel_mono (G.map ι), ← G.map_comp, hg₂, hG₁]⟩

end TensorCat
