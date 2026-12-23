import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple modules in the category of modules

Two facts on semisimple modules, stated for the objects of `ModuleCat R`: a monomorphism into a
semisimple module is the inclusion of a direct summand, and a finite direct sum of semisimple
modules is semisimple.
-/

namespace Subfactor

open CategoryTheory CategoryTheory.Limits

universe v u

variable {R : Type u} [Ring R]

/-- A monomorphism into a semisimple module has a retraction. -/
theorem isSplitMono_of_isSemisimpleModule {Z F : ModuleCat.{v} R} [IsSemisimpleModule R F]
    (i : Z ⟶ F) [Mono i] : IsSplitMono i := by
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property i.hom
    ((ModuleCat.mono_iff_injective i).1 inferInstance) LinearMap.id
  exact ⟨⟨⟨ModuleCat.ofHom h, ModuleCat.hom_ext hh⟩⟩⟩

/-- A finite direct sum of semisimple modules is semisimple. -/
theorem isSemisimpleModule_biproduct {J : Type} [Finite J] (f : J → ModuleCat.{v} R)
    (h : ∀ j, IsSemisimpleModule R (f j)) : IsSemisimpleModule R (⨁ f : ModuleCat.{v} R) :=
  IsSemisimpleModule.congr (ModuleCat.biproductIsoPi f).toLinearEquiv

end Subfactor
