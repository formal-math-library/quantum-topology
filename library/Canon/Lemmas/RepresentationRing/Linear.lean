/-
Linear maps that commute with generators of an algebra.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Prod

/-!
# Linear maps that commute with generators

Let `A` be an algebra over a commutative ring `R` and `S` a subset of `A` such that the actions of
`A` on an `R`-module are determined by the operators of the elements of `S`.  This holds for a set
of topological generators of a complete algebra and modules that are separated.  Then a linear map
of `A`-modules that commutes with `S` commutes with `A`.

## Main results

* `ComparisonTheorems.RepresentationRing.map_smul_of_generators`: the linearity over `A`.
-/

namespace ComparisonTheorems.RepresentationRing

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N] {S : Set A}

/-- A linear map that commutes with a set of generators commutes with the algebra.  The set is
assumed to determine the actions of the algebra on `M × N`. -/
theorem map_smul_of_generators
    (hS : ∀ φ ψ : A →ₐ[R] Module.End R (M × N), (∀ s ∈ S, φ s = ψ s) → φ = ψ)
    {θ : M →ₗ[R] N} (hθ : ∀ s ∈ S, ∀ x, θ (s • x) = s • θ x) (a : A) (x : M) :
    θ (a • x) = a • θ x := by
  let u : (M × N) ≃ₗ[R] M × N := (LinearEquiv.refl R M).skewProd (LinearEquiv.refl R N) θ
  have hu : ∀ z, u z = (z.1, z.2 + θ z.1) := fun _ => rfl
  let ρ : A →ₐ[R] Module.End R (M × N) := Algebra.lsmul R R (M × N)
  have h : (u.conjAlgEquiv R).toAlgHom.comp ρ = ρ := hS _ _ fun s hs => by
    refine LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := u.surjective z
    change u (s • u.symm (u z)) = s • u z
    rw [u.symm_apply_apply, hu, hu]
    exact Prod.ext rfl ((congrArg (s • z.2 + ·) (hθ s hs z.1)).trans (smul_add _ _ _).symm)
  have key : u (a • u.symm (u (x, 0))) = a • u (x, 0) :=
    LinearMap.congr_fun (DFunLike.congr_fun h a) _
  rw [u.symm_apply_apply, hu, hu] at key
  simpa using congrArg Prod.snd key

end ComparisonTheorems.RepresentationRing
