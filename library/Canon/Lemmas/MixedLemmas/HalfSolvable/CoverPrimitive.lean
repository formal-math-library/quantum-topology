/-
Primitives of sums of translates on an infinite cyclic covering.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverFilling

/-!
# Primitives of sums of translates

Let `α i` be cochains of bounded height on an infinite cyclic covering.  The cochains with a sum of
translates of the `α i` as their coboundary form a vector space, which the deck transformations
preserve.

## Main definitions

* `MixedLemmas.HalfSolvable.primitiveValues`: the values of these cochains on given chains.

## Main results

* `MixedLemmas.HalfSolvable.IsTranslatePrimitive.deck`: the translates.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n m r : ℕ} {α : Fin m → singularCochain E ℚ (n + 1)}

/-- The translate of a sum of translates. -/
theorem translateSum_deck (k : ℤ) (c : ℤ → ℚ) (φ : singularCochain E ℚ n) :
    singularCochainMap ℚ ℚ n (deck hp k) (translateSum hp c φ) =
      translateSum hp (fun j => c (j - k)) φ := by
  funext σ
  refine Eq.trans (finsum_congr fun j => ?_) (finsum_comp_equiv (Equiv.addRight k))
  show c j * φ (singularSimplexMap n (CyclicCovering.deck hp j)
    (singularSimplexMap n (CyclicCovering.deck hp k) σ)) =
      c (j + k - k) * φ (singularSimplexMap n (CyclicCovering.deck hp (j + k)) σ)
  rw [add_sub_cancel_right, CassonGordon.singularSimplexMap_deck_add]

/-- The translates of a primitive are primitives. -/
theorem IsTranslatePrimitive.deck {ξ : singularCochain E ℚ n} (h : IsTranslatePrimitive hp α ξ)
    (k : ℤ) : IsTranslatePrimitive hp α (singularCochainMap ℚ ℚ n (deck hp k) ξ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i j => c i (j - k), ?_⟩
  rw [← singularCochainMap_singularCoboundary, hc, map_sum]
  exact Finset.sum_congr rfl fun i _ => translateSum_deck hp k (c i) (α i)

variable {θ : C(E, ℝ)} (hθ : IsTurnHeight θ) {K : Set E} (hK : Bornology.IsBounded (θ '' K))
  (hα : ∀ i, IsVanishingOn (α i) Kᶜ)

include hθ hK in
/-- The sum of translates is additive in the coefficients. -/
theorem IsTurnHeight.translateSum_add {φ : singularCochain E ℚ n} (hφ : IsVanishingOn φ Kᶜ)
    (c c' : ℤ → ℚ) : translateSum hp (c + c') φ = translateSum hp c φ + translateSum hp c' φ := by
  funext σ
  refine Eq.trans (finsum_congr fun k => add_mul _ _ _) (finsum_add_distrib ?_ ?_) <;>
  exact (hθ.finite_setOf_ne_zero hp hK hφ σ).subset fun k hk h0 => hk (mul_eq_zero_of_right _ h0)

/-- The values on given chains of the primitives of the sums of translates. -/
def primitiveValues (g : Fin r → singularChain E n) : Submodule ℚ (Fin r → ℚ) where
  carrier := {v | ∃ ξ, IsTranslatePrimitive hp α ξ ∧
    ∀ i, Finsupp.linearCombination ℤ ξ (g i) = v i}
  add_mem' := by
    rintro v w ⟨ξ, ⟨c, hc⟩, hv⟩ ⟨ξ', ⟨c', hc'⟩, hw⟩
    refine ⟨ξ + ξ', ⟨c + c', ?_⟩, fun i => ?_⟩
    · rw [map_add, hc, hc', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hθ.translateSum_add hp hK (hα i) _ _).symm
    · rw [linearCombination_add_cochain, hv, hw, Pi.add_apply]
  zero_mem' := ⟨0, ⟨0, by
    rw [map_zero]
    exact (Finset.sum_eq_zero fun i _ => funext fun σ =>
      finsum_eq_zero_of_forall_eq_zero fun k => zero_mul _).symm⟩, fun i => by
    rw [linearCombination_zero_cochain, Pi.zero_apply]⟩
  smul_mem' := by
    rintro a v ⟨ξ, ⟨c, hc⟩, hv⟩
    refine ⟨a • ξ, ⟨fun i => a • c i, ?_⟩, fun i => ?_⟩
    · rw [map_smul, hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => funext fun σ => ?_
      exact (smul_finsum a _).trans (finsum_congr fun k => (mul_assoc _ _ _).symm)
    · rw [linearCombination_smul_cochain, hv, Pi.smul_apply]

end MixedLemmas.HalfSolvable
