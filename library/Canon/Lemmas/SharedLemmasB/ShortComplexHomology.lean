import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of a short complex of modules

The homology of a short complex of modules is the kernel of its second map modulo the range of the
first one.  So every quotient of the kernel by the range is the homology.

## Main results

* `SharedLemmasB.ShortComplexHomology.exists_surjective`: the map from the kernel onto the homology.
* `SharedLemmasB.ShortComplexHomology.nonempty_linearEquiv`: every such quotient is the homology.
-/

open CategoryTheory

universe u v

namespace SharedLemmasB.ShortComplexHomology

variable {R : Type u} [Ring R] (S : ShortComplex (ModuleCat.{v} R))

/-- The homology of a short complex of modules is the kernel of the second map modulo the range of
the first. -/
theorem exists_surjective :
    ∃ π : LinearMap.ker S.g.hom →ₗ[R] S.homology, Function.Surjective π ∧
      ∀ x, π x = 0 ↔ (x : S.X₂) ∈ LinearMap.range S.f.hom := by
  obtain ⟨e⟩ : Nonempty (S.homology ≃ₗ[R]
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)) :=
    ⟨S.moduleCatHomologyIso.toLinearEquiv⟩
  refine ⟨e.symm.toLinearMap ∘ₗ (LinearMap.range S.moduleCatToCycles).mkQ,
    e.symm.surjective.comp (Submodule.mkQ_surjective _), fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩

/-- A linear map from the kernel of the second map onto a module that vanishes exactly on the range
of the first identifies the homology with this module. -/
theorem nonempty_linearEquiv {E : Type*} [AddCommGroup E] [Module R E]
    (F : LinearMap.ker S.g.hom →ₗ[R] E) (hF : Function.Surjective F)
    (h : ∀ x, F x = 0 ↔ (x : S.X₂) ∈ LinearMap.range S.f.hom) :
    Nonempty (S.homology ≃ₗ[R] E) := by
  obtain ⟨π, hπ, h'⟩ := exists_surjective S
  exact ⟨(π.quotKerEquivOfSurjective hπ).symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun x => (h' x).trans (h x).symm)).trans (F.quotKerEquivOfSurjective hF))⟩

end SharedLemmasB.ShortComplexHomology
