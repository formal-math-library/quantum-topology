/-
Semisimple modules as the modules whose submodules are direct summands, in categorical form.
-/
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple modules and split monomorphisms

* `TensorCat.moduleCat_isSemisimpleModule_iff_forall_mono_exists_retraction`: a module is
  semisimple exactly when every monomorphism into it, in the category of modules, has a
  retraction.

The statement uses Mathlib only.
-/

namespace TensorCat

open CategoryTheory

universe v u

variable {R : Type u} [Ring R]

/-- A module is semisimple exactly when every monomorphism into it has a retraction: a
submodule with a complement is the image of a projection, and the kernel of a retraction of
the inclusion of a submodule is a complement of it. -/
theorem moduleCat_isSemisimpleModule_iff_forall_mono_exists_retraction (M : ModuleCat.{v} R) :
    IsSemisimpleModule R M ↔
      ∀ (N : ModuleCat.{v} R) (f : N ⟶ M), Mono f → ∃ r : M ⟶ N, f ≫ r = 𝟙 N := by
  constructor
  · intro h N f hf
    obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property f.hom
      ((ModuleCat.mono_iff_injective f).1 hf) LinearMap.id
    exact ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩
  · intro h
    refine (isSemisimpleModule_iff R M).2 ⟨fun N => ?_⟩
    have hmono : Mono (ModuleCat.ofHom N.subtype) :=
      (ModuleCat.mono_iff_injective _).2 N.injective_subtype
    obtain ⟨r, hr⟩ := h (ModuleCat.of R N) (ModuleCat.ofHom N.subtype) hmono
    exact ⟨LinearMap.ker r.hom, LinearMap.isCompl_of_proj fun x =>
      congrArg (fun g : ModuleCat.of R N ⟶ ModuleCat.of R N => g.hom x) hr⟩

end TensorCat
