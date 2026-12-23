/-
Ends that an isomorphism carries to ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Unglued ends

A vertex fills its ends outside a list of glued ones when every isomorphism that keeps the parity
carries each of them to a conjugate of an end.  Then actions at the glued ends extend to all ends.

## Main definitions

* `LowDimensionalTopology.GraphSystems.FillsEnds`.

## Main results

* `LowDimensionalTopology.GraphSystems.FillsEnds.exists_actsOnEnds`.

This file contains lemmas and auxiliary definitions only.
-/

namespace LowDimensionalTopology.GraphSystems

universe u

variable {G G' : Type u} [Group G] [Group G'] (X : MarkedVertex G) (X' : MarkedVertex G')

/-- Every isomorphism that keeps the parity carries each end outside the list to an end. -/
def FillsEnds (glued : List ℕ) : Prop :=
  ∀ ψ : G ≃* G', KeepsParity X X' ψ → ∀ e ∈ X.ends, e ∉ glued →
    ∃ e' ∈ X'.ends, ∃ M, (X.mark e).ActsBy ψ.toMonoidHom (X'.mark e') M

variable {X X'}

/-- A vertex with all ends glued fills its ends. -/
theorem fillsEnds_of_subset {glued : List ℕ} (h : X.ends ⊆ glued) : FillsEnds X X' glued :=
  fun _ _ _ he hne => absurd (h he) hne

/-- **Actions at the glued ends extend to all ends.** -/
theorem FillsEnds.exists_actsOnEnds {glued : List ℕ} (h : FillsEnds X X' glued) {ψ : G ≃* G'}
    (hψ : KeepsParity X X' ψ) {σ : ℕ → ℕ} {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hact : ∀ e ∈ X.ends, e ∈ glued →
      σ e ∈ X'.ends ∧ (X.mark e).ActsBy ψ.toMonoidHom (X'.mark (σ e)) (M e)) :
    ∃ σ' M', (∀ e ∈ glued, σ' e = σ e ∧ M' e = M e) ∧ ActsOnEnds X X' ψ σ' M' := by
  classical
  choose τ hτ N hN using fun e (he : e ∈ X.ends) (hne : e ∉ glued) => h ψ hψ e he hne
  refine ⟨fun e => if he : e ∈ X.ends ∧ e ∉ glued then τ e he.1 he.2 else σ e,
    fun e => if he : e ∈ X.ends ∧ e ∉ glued then N e he.1 he.2 else M e,
    fun e he => ⟨dif_neg fun h => h.2 he, dif_neg fun h => h.2 he⟩, fun e he => ?_⟩
  by_cases hg : e ∈ glued
  · simpa [hg] using hact e he hg
  · simpa [he, hg] using And.intro (hτ e he hg) (hN e he hg)

end LowDimensionalTopology.GraphSystems
