/-
Part of the Canon library: the `n`-equivalence of knots.
-/
import Canon.Vassiliev.NEquivalence
import Canon.Lemmas.Vassiliev.SingularFiltration

/-!
# `n`-equivalence of knots

The facts about `Vassiliev.NEquivalent` that are used to build on it.

* `Vassiliev.nEquivalent_iff_sub_mem`: two knot types are `n`-equivalent exactly when their
  difference lies in `𝒦_{n+1}`.
* `Vassiliev.nEquivalent_iff_forall_linearMap`: the groups of values may be taken in any universe.
* `Vassiliev.nEquivalent_knotType_iff`: two knots in `ℝ³` have `n`-equivalent knot types exactly
  when every Vassiliev invariant of knots of order at most `n` with values in an abelian group
  takes the same value on both.
-/

open scoped Manifold

namespace Vassiliev

open Knot

universe u

variable {n : ℕ} {K₁ K₂ : KnotType}

/-- Two knot types are `n`-equivalent exactly when their difference in the algebra of knots lies
in `𝒦_{n+1}`. -/
theorem nEquivalent_iff_sub_mem :
    NEquivalent n K₁ K₂ ↔
      KnotAlgebra.of K₁ - KnotAlgebra.of K₂ ∈ singularKnotFiltration (n + 1) := by
  constructor
  · intro h
    exact (Submodule.Quotient.eq _).1
      (h _ (singularKnotFiltration (n + 1)).mkQ (by rw [Submodule.ker_mkQ]))
  · intro h A _ v hv
    have h0 := hv h
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0

/-- Every submodule of the algebra of knots is the kernel of an additive function with values in
an abelian group of any given universe. -/
theorem exists_linearMap_ker_eq (S : Submodule ℤ KnotAlgebra) :
    ∃ (A : Type u) (_ : AddCommGroup A) (φ : KnotAlgebra →ₗ[ℤ] A), LinearMap.ker φ = S := by
  refine ⟨ULift.{u} (KnotAlgebra ⧸ S), inferInstance,
    (ULift.moduleEquiv (R := ℤ) (M := KnotAlgebra ⧸ S)).symm.toLinearMap ∘ₗ S.mkQ, ?_⟩
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

/-- In the definition of `n`-equivalence the groups of values may be taken in any universe. -/
theorem nEquivalent_iff_forall_linearMap :
    NEquivalent n K₁ K₂ ↔ ∀ (A : Type u) [AddCommGroup A] (v : KnotAlgebra →ₗ[ℤ] A),
      singularKnotFiltration (n + 1) ≤ LinearMap.ker v →
        v (KnotAlgebra.of K₁) = v (KnotAlgebra.of K₂) := by
  rw [nEquivalent_iff_sub_mem]
  constructor
  · intro h A _ v hv
    have h0 := hv h
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0
  · intro h
    obtain ⟨A, _, φ, hφ⟩ := exists_linearMap_ker_eq.{u} (singularKnotFiltration (n + 1))
    have h0 := h A φ hφ.ge
    rw [← hφ, LinearMap.mem_ker, map_sub, h0, sub_self]

/-- Two knots in `ℝ³` have `n`-equivalent knot types exactly when every Vassiliev invariant of
knots of order at most `n` with values in an abelian group takes the same value on both. -/
theorem nEquivalent_knotType_iff
    {L₁ L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    NEquivalent n L₁.knotType L₂.knotType ↔ ∀ (A : Type u) [AddCommGroup A]
      (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Link.IsVassilievOfOrderLE n v → v L₁ = v L₂ := by
  rw [nEquivalent_iff_sub_mem]
  constructor
  · intro h A _ v hv
    obtain ⟨φ, hφ⟩ := exists_linearMap_of_quot (Quot.lift v fun a b hab => hv.1 a b hab)
    have hker : singularKnotFiltration (n + 1) ≤ LinearMap.ker φ := by
      refine (singularKnotFiltration_succ_le_ker_iff n φ).2 ?_
      rw [show (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
        φ (KnotAlgebra.of L.knotType)) = v from funext hφ]
      exact hv
    have h0 := hker h
    rwa [LinearMap.mem_ker, map_sub, hφ, hφ, sub_eq_zero] at h0
  · intro h
    obtain ⟨A, _, φ, hφ⟩ := exists_linearMap_ker_eq.{u} (singularKnotFiltration (n + 1))
    have h0 := h A (fun L => φ (KnotAlgebra.of L.knotType))
      ((singularKnotFiltration_succ_le_ker_iff n φ).1 hφ.ge)
    rw [← hφ, LinearMap.mem_ker, map_sub, h0, sub_self]

end Vassiliev
