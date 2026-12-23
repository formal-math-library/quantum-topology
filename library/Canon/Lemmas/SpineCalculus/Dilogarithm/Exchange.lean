/-
Replacing a part of a contracted network.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exchange of a part of a contraction

A contraction is a sum over states `σ : F → X` of a product over nodes `T`. When two networks
share the nodes `K`, whose weights see only the states of the legs `B`, and their other parts have
proportional sums at every state of `B`, the contractions are proportional.

## Main results

* `SpineCalculus.sum_prod_exchange`: the exchange.
-/

open Finset

namespace SpineCalculus

/-- A sum over all states is a sum over the states of some legs of the sums over the others. -/
theorem sum_fiberwise_comp {F B X R : Type*} [Fintype F] [DecidableEq F] [Fintype B]
    [DecidableEq B] [Fintype X] [DecidableEq X] [AddCommMonoid R] (j : B → F)
    (Φ : (F → X) → R) :
    ∑ σ, Φ σ = ∑ τ : B → X, ∑ σ ∈ univ.filter (fun σ : F → X => σ ∘ j = τ), Φ σ :=
  (sum_fiberwise univ (fun σ => σ ∘ j) Φ).symm

/-- If two networks share nodes which see only the common legs and the rest of the one is a
constant times the rest of the other at every state of these legs, the contraction of the one is
that constant times the contraction of the other. -/
theorem sum_prod_exchange {F F' T T' B K X R : Type*} [Fintype F] [DecidableEq F] [Fintype F']
    [DecidableEq F'] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype B]
    [DecidableEq B] [Fintype K] [Fintype X] [DecidableEq X] [CommRing R] (j : B → F) (j' : B → F')
    (k : K ↪ T) (k' : K ↪ T') (w : T → (F → X) → R) (w' : T' → (F' → X) → R)
    (g : K → (B → X) → R) (hk : ∀ x σ, w (k x) σ = g x (σ ∘ j))
    (hk' : ∀ x σ, w' (k' x) σ = g x (σ ∘ j')) (a : R)
    (hloc : ∀ τ : B → X,
      ∑ σ ∈ univ.filter (fun σ : F → X => σ ∘ j = τ), ∏ t ∈ (univ.map k)ᶜ, w t σ =
        a * ∑ σ ∈ univ.filter (fun σ : F' → X => σ ∘ j' = τ), ∏ t ∈ (univ.map k')ᶜ, w' t σ) :
    ∑ σ, ∏ t, w t σ = a * ∑ σ, ∏ t, w' t σ := by
  rw [sum_fiberwise_comp j, sum_fiberwise_comp j' (fun σ => ∏ t, w' t σ), mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  have h : ∀ σ ∈ univ.filter (fun σ : F → X => σ ∘ j = τ),
      ∏ t, w t σ = (∏ x, g x τ) * ∏ t ∈ (univ.map k)ᶜ, w t σ := fun σ hσ => by
    rw [← prod_mul_prod_compl (univ.map k), prod_map]
    simp only [hk, (mem_filter.1 hσ).2]
  have h' : ∀ σ ∈ univ.filter (fun σ : F' → X => σ ∘ j' = τ),
      ∏ t, w' t σ = (∏ x, g x τ) * ∏ t ∈ (univ.map k')ᶜ, w' t σ := fun σ hσ => by
    rw [← prod_mul_prod_compl (univ.map k'), prod_map]
    simp only [hk', (mem_filter.1 hσ).2]
  rw [sum_congr rfl h, sum_congr rfl h', ← mul_sum, ← mul_sum, hloc τ]
  ring

end SpineCalculus
