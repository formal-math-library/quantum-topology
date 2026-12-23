import Canon.LanglandsStatement.HeckeFunctorsAct
import Canon.Lemmas.SatakeTheory.TransportPrisms

/-!
# Uniqueness of comparisons of transports

A transport with coCartesian components has, up to homotopy, one comparison with any other
transport along the same edge.

## Main results

* `SatakeTheory.IsTransportComparison.exists_homotopy`: two comparisons between the same transports
  are joined by a prism in the fibre whose third side is constant.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {X S K : SSet.{u}} {p : X ⟶ S} {s v : S _⦋0⦌}

/-- Two comparisons from a transport with coCartesian components to another are homotopic: they
are two sides of a prism in the fibre whose third side is constant at the end of the second
transport. -/
theorem IsTransportComparison.exists_homotopy [Quasicategory S] (hp : InnerFibration p)
    {e : Edge s v} {c c' : K ⊗ Δ[1] ⟶ X} {θ θ' : K ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})}
    (hc : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (h : IsTransportComparison p e c c' θ) (h' : IsTransportComparison p e c c' θ') :
    ∃ t : K ⊗ Δ[2] ⟶ (fibre p v : SSet.{u}), K ◁ stdSimplex.δ 2 ≫ t = θ ∧
      K ◁ stdSimplex.δ 1 ≫ t = θ' ∧
      (K ◁ stdSimplex.δ 0 ≫ t) ≫ (fibre p v).ι = fst K Δ[1] ≫ ι₁ ≫ c' := by
  obtain ⟨ρ, hρp, h₂, h₀, h₁⟩ := h
  obtain ⟨ρ', hρ'p, h₂', h₀', h₁'⟩ := h'
  exact exists_homotopy_of_prisms hp hc hρp h₂ h₀ h₁ hρ'p h₂' h₀' h₁'

end SatakeTheory
