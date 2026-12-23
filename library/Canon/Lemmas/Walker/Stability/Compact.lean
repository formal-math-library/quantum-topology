/-
The irreducible meetings of two families of representations are compact if the reducible ones are
clean.
-/
import Canon.Lemmas.Walker.BaseCase.Count
import Canon.Lemmas.Walker.Stability.Pairs

/-!
# Compactness of the irreducible meetings

Let `f t` and `h t` be smooth families of injective maps from the representations of the free groups
`G₁` and `G₂` to those of `Γ`, which commute with conjugation.  If their reducible meetings are
clean for all times in a compact set, then all irreducible meetings at these times lie in one
compact set of pairs of irreducible classes.

## Main result

* `ComparisonTheorems.Walker.exists_isCompact_meetings_of_isCleanPair`
-/

open Matrix Topology Filter Set SU2Rep Function
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {Γ G₁ G₂ ι₁ ι₂ κ : Type*} [Group Γ] [Group G₁] [Group G₂] [Fintype ι₁] [Fintype ι₂]
  [Fintype κ] {y : κ → Γ}
  {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : ℝ → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
  {H : ℝ × irreducibleLocus G₂ → irreducibleLocus Γ}
  (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
    (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
  (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
    (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ F ∧ ∀ t τ, F (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h t τ γ).1 p q)
  (hfc : ∀ t g σ, f t (conj g σ) = conj g (f t σ)) (hhc : ∀ t g τ, h t (conj g τ) = conj g (h t τ))
  (hfi : ∀ t, Injective (f t)) (hhi : ∀ t, Injective (h t))
  (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
    (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ))
  (hH : ∀ t τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
    (H (t, ⟨RepSpace.mk τ, hτ⟩)).1 = RepSpace.mk (h t τ))
  (hy : Surjective (FreeGroup.lift y)) (b₁ : FreeGroupBasis ι₁ G₁) (b₂ : FreeGroupBasis ι₂ G₂)

include hf hh hfc hhc hfi hhi hF hH hy b₁ b₂

/-- **Compactness of the irreducible meetings**, if the reducible ones are clean. -/
theorem exists_isCompact_meetings_of_isCleanPair {S : Set ℝ} (hS : IsCompact S)
    (hc : ∀ t ∈ S, ∀ σ τ, f t σ = h t τ → ¬SU2Rep.IsIrreducible σ → IsCleanPair (f t) (h t) σ τ) :
    ∃ K : Set (irreducibleLocus G₁ × irreducibleLocus G₂), IsCompact K ∧
      ∀ t ∈ S, ∀ a b, F (t, a) = H (t, b) → (a, b) ∈ K := by
  refine exists_isCompact_meetings (continuous_of_smoothFamily hf) (continuous_of_smoothFamily hh)
    hhc hF hH hS fun t ht σ τ hm hr => ?_
  have hσ : ¬SU2Rep.IsIrreducible σ := fun hσ =>
    hr ⟨hσ, isIrreducible_of_eq (hfc t) (hhc t) (hfi t) hm hσ⟩
  filter_upwards [eventually_not_isIrreducible_pair hf hh hfc hhc hy b₁ b₂ (hhi t) hm
    (hc t ht σ τ hm hσ) hσ] with q hq hq0 hirr
  exact hq hq0 hirr.1

end ComparisonTheorems.Walker
