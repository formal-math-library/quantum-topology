import Canon.Other.Proofs.Braid.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Density of images on irreducible subrepresentations

Irreducible subrepresentations of unitary representations, and density of the image in the special
unitary group of such a subspace: the ingredients of braiding universality of anyons.
-/

namespace Canon

section

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A subspace is an irreducible subrepresentation of a unitary representation: it is non-zero,
invariant, and has no invariant subspace other than zero and itself.


-/
def IsIrreducibleSubrep (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (W : Submodule ℂ H) : Prop :=
  W ≠ ⊥ ∧ (∀ g, ∀ x ∈ W, ρ g x ∈ W) ∧
    ∀ U : Submodule ℂ H, U ≤ W → (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = W

/-- The image of a unitary representation is dense in the special unitary group of a subspace `W`:
every isometry of `W` with determinant one is a limit, in operator norm on `W`, of operators in
the image. For invariant `W` the closed image in `U(W)` then contains `SU(W)`.


-/
def IsDenseInSpecialUnitary (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (W : Submodule ℂ H) : Prop :=
  ∀ u : W ≃ₗᵢ[ℂ] W, LinearMap.det (u.toLinearEquiv : W →ₗ[ℂ] W) = 1 →
    ∀ ε > (0 : ℝ), ∃ g : G, ∀ x : W, ‖ρ g x - u x‖ ≤ ε * ‖x‖

end

end Canon
