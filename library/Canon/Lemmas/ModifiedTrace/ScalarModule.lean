/-
Modules with scalar endomorphisms.
-/
import Canon.ModifiedTrace
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Modules with scalar endomorphisms

A semisimple module over an algebra is simple when its endomorphisms are the scalars, and over an
algebraically closed field a simple module that is finite over a finite-dimensional algebra has
scalar endomorphisms. A module that is a finite product of modules is a direct sum of them in the
category of modules.
-/

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat

universe v w u

namespace ModifiedTrace.ScalarModule

variable {k : Type u} [Field k] {A : Type w} [Ring A] [Algebra k A]

/-- A module that is a finite product of modules, as a direct sum of them. -/
def biconeOfEquiv {n : ℕ} {S : Fin n → Type v} [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]
    {M : ModuleCat.{v} A} (e : M ≃ₗ[A] ∀ i, S i) : Bicone fun i => ModuleCat.of A (S i) where
  pt := M
  π i := ModuleCat.ofHom (LinearMap.proj i ∘ₗ e.toLinearMap)
  ι i := ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ LinearMap.single A S i)
  ι_π i j := by
    split_ifs with h
    · subst h
      ext x
      simp
    · ext x
      simp [Pi.single_eq_of_ne' h]

/-- A module that is a finite product of modules is a direct sum of them. -/
theorem nonempty_isBilimit_biconeOfEquiv {n : ℕ} {S : Fin n → Type v} [∀ i, AddCommGroup (S i)]
    [∀ i, Module A (S i)] {M : ModuleCat.{v} A} (e : M ≃ₗ[A] ∀ i, S i) :
    Nonempty (biconeOfEquiv e).IsBilimit := by
  have h : ∑ i, ModuleCat.ofHom (LinearMap.proj i ∘ₗ e.toLinearMap) ≫
      ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ LinearMap.single A S i) = 𝟙 M := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => e.injective (funext fun j => ?_))
    simp [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact ⟨isBilimitOfTotal _ h⟩

/-- An object of a category of modules has scalar endomorphisms when the module has. -/
theorem isSimple_iff (M : ModuleCat.{v} A) :
    ModifiedTrace.IsSimple k M ↔ Function.Bijective (algebraMap k (Module.End A M)) := by
  have h : (fun a : k => a • 𝟙 M) =
      (fun g => ModuleCat.ofHom g) ∘ algebraMap k (Module.End A M) := rfl
  rw [ModifiedTrace.IsSimple, h]
  exact Function.Bijective.of_comp_iff'
    ⟨fun a b h => congrArg ModuleCat.Hom.hom h, fun f => ⟨f.hom, rfl⟩⟩ _

/-- A module with scalar endomorphisms is not zero. -/
theorem nontrivial_of_isSimple {M : ModuleCat.{v} A} (h : ModifiedTrace.IsSimple k M) :
    Nontrivial M := by
  by_contra hM
  rw [not_nontrivial_iff_subsingleton] at hM
  exact zero_ne_one (((isSimple_iff M).1 h).1 (a₁ := (0 : k)) (a₂ := 1)
    (LinearMap.ext fun x => Subsingleton.elim _ _))

/-- A semisimple module with scalar endomorphisms is simple. -/
theorem isSimpleModule_of_isSimple {M : ModuleCat.{v} A} [IsSemisimpleModule A M]
    (h : ModifiedTrace.IsSimple k M) : IsSimpleModule A M := by
  have := nontrivial_of_isSimple h
  rw [isSimple_iff] at h
  refine (isSimpleModule_iff A M).2 { eq_bot_or_eq_top := fun N => ?_ }
  obtain ⟨N', hN⟩ := exists_isCompl N
  obtain ⟨c, hc⟩ := h.2 (N.projection N' hN)
  rcases eq_or_ne c 0 with rfl | hc0
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have := LinearMap.congr_fun hc x
    rw [map_zero, LinearMap.zero_apply] at this
    rw [this, Submodule.projection_apply_of_mem_left hN hx]
  · refine Or.inr (Submodule.eq_top_iff'.2 fun x => ?_)
    have hx : c • x = N.projection N' hN x := LinearMap.congr_fun hc x
    have h1 : algebraMap k A c • x ∈ N := by
      rw [algebraMap_smul, hx]
      exact Submodule.projection_apply_mem hN x
    simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hc0] using N.smul_mem (algebraMap k A c⁻¹) h1

/-- A vector space with scalar endomorphisms is a line. -/
theorem finrank_eq_one_of_isSimple {V : ModuleCat.{v} k} (h : ModifiedTrace.IsSimple k V) :
    Module.finrank k V = 1 :=
  isSimpleModule_iff_finrank_eq_one.1 (isSimpleModule_of_isSimple h)

/-- The endomorphisms of the line `k` are the scalars. -/
theorem isSimple_self : ModifiedTrace.IsSimple k (ModuleCat.of k k) :=
  ⟨fun a b h => by simpa using congrArg (fun g => g.hom (1 : k)) h,
    fun f => ⟨f.hom (1 : k), ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩⟩

variable [IsAlgClosed k] [FiniteDimensional k A]

/-- **Schur's lemma.** A finite simple module over a finite-dimensional algebra over an
algebraically closed field has scalar endomorphisms. -/
theorem isSimple_of_isSimpleModule {M : ModuleCat.{v} A} [Module.Finite A M] [IsSimpleModule A M] :
    ModifiedTrace.IsSimple k M := by
  have : FiniteDimensional k M := Module.Finite.trans A M
  exact (isSimple_iff M).2 (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k)

end ModifiedTrace.ScalarModule
