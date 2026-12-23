/-
The words of a Heegaard splitting, those of the second handlebody read through a map.
-/
import Canon.Casson.Heegaard

/-!
# Twisted words

When one handlebody of a Heegaard splitting is reglued along a map `f` of the surface, a loop `γ`
of the surface reads in that handlebody what the loop `f ∘ γ` read before. So a marking of the old
splitting gives the words of the new one, if `f` fixes the base point and the disc of the marking.

## Main definition

* `ComparisonTheorems.Walker.HasTwistedWords o H₁ H₂ f u v`: some marking gives the words `u` in `H₁`
  and, after `f`, the words `v` in `H₂`.
-/

open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ}

/-- The splitting of the manifold `M`, oriented by `o`, into `H₁` and `H₂` has a marking whose base
point and disc are fixed by the map `f` of the surface, and in which the generators of the group of
the punctured surface become the words `u` in the group of `H₁`, while their images under `f` become
the words `v` in the group of `H₂`. -/
def HasTwistedWords (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (f : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) (u v : Fin (2 * g) → FreeGroup (Fin g)) : Prop :=
  ∃ (x₀ : M) (hx₀ : x₀ ∈ H₁ ∩ H₂) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ) (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
    (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
    IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧
      f ⟨x₀, hx₀⟩ = ⟨x₀, hx₀⟩ ∧
      (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ puncturedSurface H₁ H₂ ψ → f y = y) ∧
      (∀ k, x₁.repr (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
        (c k)) = u k) ∧
      ∀ k, ∃ (γ : Path (⟨x₀, hψ⟩ : ↥(puncturedSurface H₁ H₂ ψ)) ⟨x₀, hψ⟩)
        (δ : Path (⟨x₀, hx₀.2⟩ : ↥H₂) ⟨x₀, hx₀.2⟩),
        FundamentalGroup.fromPath (.mk γ) = c k ∧ (∀ t, (δ t : M) = f ⟨γ t, (γ t).2.1⟩) ∧
          x₂.repr (FundamentalGroup.fromPath (.mk δ)) = v k

end ComparisonTheorems.Walker
