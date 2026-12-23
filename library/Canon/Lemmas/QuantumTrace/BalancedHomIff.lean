/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.GluingHom

/-!
# The gluing map of balanced Chekhov–Fock algebras on monomials

A surface glued to itself along two boundary edges has one algebra map from its balanced
Chekhov–Fock algebra to that of the surface before the gluing in which every monomial keeps its
exponents, the exponent of the glued edge being taken at both edges that it comes from.

## Main results

* `Surface.IdealTriangulation.SelfGluing.eq_balancedHom_iff`: this map and its values.
-/

namespace Surface.IdealTriangulation

open Skein

universe u v w

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v} [Fintype F₁]
  [Fintype F] {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  {R : Type*} [CommRing R]

/-- **The gluing map of balanced Chekhov–Fock algebras** is the only algebra map that sends the
monomial with the balanced exponents `k` to the monomial with the exponents `k ∘ G.edgeMap`: the
exponent of the glued edge at both edges that it comes from, and the same exponents elsewhere. -/
theorem SelfGluing.eq_balancedHom_iff (G : SelfGluing T₁ T) (w : Rˣ)
    (θ : ChekhovFock.balanced w T.side →ₐ[R] ChekhovFock.balanced w T₁.side) :
    θ = G.balancedHom w ↔ ∀ (k : E → ℤ) (hk : k ∈ balancedExponents T.side),
      θ ⟨ChekhovFock.monomial w T.side k, ChekhovFock.monomial_mem_balanced w T.side hk⟩ =
        ⟨ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap),
          ChekhovFock.monomial_mem_balanced w T₁.side (G.comp_edgeMap_mem hk)⟩ := by
  refine ⟨fun h k hk => h ▸ G.balancedHom_monomial w hk, fun h => AlgHom.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (QuantumTorus.latticeEquiv (R := R) w (edgeForm T.side)
    (balancedExponents T.side)).surjective x
  refine congrArg (fun f => f y) (QuantumTorus.algHom_ext
    (f := θ.comp (QuantumTorus.latticeEquiv w _ (balancedExponents T.side)).toAlgHom)
    (g := (G.balancedHom w).comp (QuantumTorus.latticeEquiv w _ _).toAlgHom) fun k => ?_)
  have hk : QuantumTorus.latticeEquiv (R := R) w _ _ (QuantumTorus.e w _ k) = _ :=
    latticeEquiv_e w T.side k
  exact (congrArg θ hk).trans ((h k k.2).trans ((congrArg (G.balancedHom w) hk).trans
    (G.balancedHom_monomial w k.2)).symm)

end Surface.IdealTriangulation
