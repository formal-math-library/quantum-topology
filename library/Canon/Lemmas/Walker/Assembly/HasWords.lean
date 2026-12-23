/-
Heegaard splittings with a marking in which the two inclusions are given words.
-/
import Canon.Casson.Heegaard

/-!
# The words of a Heegaard splitting

In a marking of a Heegaard splitting of genus `g` the free generators of the group of the punctured
surface become words in the free generators of the groups of the two handlebodies.

## Main definition

* `ComparisonTheorems.Walker.HasWords o H₁ H₂ u v`: some marking gives the words `u` and `v`.
-/

open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ}

/-- The splitting of the manifold `M`, oriented by `o`, into `H₁` and `H₂` has a marking in which
the generators of the group of the punctured surface become the words `u` in the group of `H₁` and
the words `v` in that of `H₂`. -/
def HasWords (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (u v : Fin (2 * g) → FreeGroup (Fin g)) : Prop :=
  ∃ (x₀ : M) (hx₀ : x₀ ∈ H₁ ∩ H₂) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ) (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
    (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
    IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧
      (∀ k, x₁.repr (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
        (c k)) = u k) ∧
      ∀ k, x₂.repr (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
        (c k)) = v k

end ComparisonTheorems.Walker
