/-
Modules with a filtration whose successive quotients are free over a ring of scalars.
-/
import Canon.Lemmas.Tilting.Filtration
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Freeness along filtrations

A module with a finite filtration whose successive quotients are free over a ring of scalars is
itself free over that ring: every step of the filtration splits over the ring of scalars.
-/

namespace Tilting

variable {A : Type*} [Ring A] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)] {V : Type*} [AddCommGroup V] [Module A V]

/-- Freeness passes along filtrations: if every member of the family `W` is free over a ring of
scalars `k` acting compatibly, then so is every module that has a filtration with subquotients
in the family. -/
theorem HasFiltration.free (k : Type*) [Ring k] [SMul k A] [Module k V] [IsScalarTower k A V]
    [∀ i, Module k (W i)] [∀ i, IsScalarTower k A (W i)] [∀ i, Module.Free k (W i)]
    (h : HasFiltration A W V) : Module.Free k V := by
  rw [hasFiltration_iff_reflTransGen] at h
  suffices H : ∀ N : Submodule A V,
      Relation.ReflTransGen (IsFiltrationStep W) ⊥ N → Module.Free k N by
    have := H ⊤ h
    exact Module.Free.of_equiv ((Submodule.topEquiv (R := A) (M := V)).restrictScalars k)
  intro N hN
  induction hN with
  | refl => infer_instance
  | @tail N N' _ hstep ih =>
    obtain ⟨hle, i, ⟨e⟩⟩ := hstep
    let f : N →ₗ[k] N' := (Submodule.inclusion hle).restrictScalars k
    let g : N' →ₗ[k] W i := (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).restrictScalars k
    have hfg : Function.Exact f g := by
      intro y
      change e ((N.submoduleOf N').mkQ y) = 0 ↔ _
      rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        exact ⟨⟨y.1, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.2
    obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id
      (e.surjective.comp (Submodule.mkQ_surjective _))
    exact Module.Free.of_equiv
      (hfg.splitSurjectiveEquiv (Submodule.inclusion_injective hle) ⟨l, hl⟩).1.symm

end Tilting
