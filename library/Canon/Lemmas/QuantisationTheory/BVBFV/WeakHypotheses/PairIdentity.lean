/-
Two vertices with two parallel pairs sum to zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairLoop

/-!
# Two parallel pairs

Fix two pairs whose `A`-fields lie at the first vertex and whose `B`-fields lie at the second one.
The master equation gives a sum over the four ways of distributing the second pair; unimodularity
removes the two ways with a loop and exchanging vertices and pairs removes the one with opposite
directions.  So the parallel way vanishes by itself, as a form at each point.

## Main results

* `QuantisationTheory.BVBFV.pairSum_parallel_eq_zero`: **parallel pairs sum to zero.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- The distributions of the second pair, one by one. -/
theorem pairSum_prefix_eq_sum {r : ℕ} (w : Fin r → ι ⊕ ι) (x : P.M)
    (Φ : HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ) :
    pairSum V G w x Φ (fun {_} π => slotVertex (π.symm (Fin.castAdd r 0)) = 0 ∧
        slotVertex (π.symm (Fin.castAdd r 1)) = 1) =
      ∑ z : Fin (0 + 2) × Fin (0 + 2),
        pairSum V G w x Φ (fun {_} π => HasPattern ![0, 1, z.1, z.2] π) := by
  simp only [pairSum]
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) Finset.sum_comm
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) Finset.sum_comm
  by_cases h : IsPairNumbering w π ∧ slotVertex (π.symm (Fin.castAdd r 0)) = 0 ∧
      slotVertex (π.symm (Fin.castAdd r 1)) = 1
  · rw [if_pos h, Finset.sum_eq_single (slotVertex (π.symm (Fin.castAdd r 2)),
      slotVertex (π.symm (Fin.castAdd r 3))), if_pos ⟨h.1, fun k => by
        fin_cases k <;> simp [h.2.1, h.2.2]⟩]
    · exact fun z _ hz => if_neg fun h' => hz (Prod.ext (h'.2 2).symm (h'.2 3).symm)
    · simp
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun z _ => if_neg fun h' => h ⟨h'.1, h'.2 0, h'.2 1⟩).symm

/-- **Parallel pairs sum to zero.** -/
theorem pairSum_parallel_eq_zero (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    pairSum V G w.get x (fun a b => wedgeValue [a, b] v)
      (fun {_} π => HasPattern ![0, 1, 0, 1] π) = 0 := by
  set Φ := fun a b : HomForm (EuclideanSpace ℝ (Fin (n + 1))) => wedgeValue [a, b] v
  have hΦ : ∀ a b, Φ b a = (-1) ^ (a.1 * b.1) * Φ a b := fun a b => by
    simp only [Φ]
    rw [wedgeValue_swap b a [] v, Nat.mul_comm]
  have h := (pairSum_prefix_eq_sum (G := G) w.get x Φ).symm.trans
    (pairSum_prefix_eq_zero hcme w x v)
  have h00 : pairSum V G w.get x Φ (fun {_} π => HasPattern ![0, 1, 0, 0] π) = 0 :=
    pairSum_loop_eq_zero hV w.get x v rfl rfl
  have hloop : pairSum V G w.get x Φ (fun {_} π => HasPattern ![1, 0, 0, 0] π) = 0 :=
    pairSum_loop_eq_zero hV w.get x v rfl rfl
  have hex : pairSum V G w.get x Φ (fun {_} π => HasPattern ![0, 0, 1, 0] π) = 0 := by
    rw [pairSum_exchange w.get x (C := fun {_} π => HasPattern ![1, 0, 0, 0] π)
      (C' := fun {_} π => HasPattern ![0, 0, 1, 0] π) fun τ π _ => ?_, hloop, mul_zero]
    rw [hasPattern_exchange, show (![0, 0, 1, 0] : Fin 4 → Fin (0 + 2)) ∘ ![2, 3, 0, 1] =
      ![1, 0, 0, 0] from funext (by decide)]
  have h11 : pairSum V G w.get x Φ (fun {_} π => HasPattern ![0, 1, 1, 1] π) = 0 := by
    rw [pairSum_relabel w.get x hΦ (C := fun {_} π => HasPattern ![0, 0, 1, 0] π)
      (C' := fun {_} π => HasPattern ![0, 1, 1, 1] π) fun τ π _ => ?_, hex, neg_zero]
    rw [hasPattern_relabel, show (fun k => ((![0, 1, 1, 1] : Fin 4 → Fin (0 + 2))
      (![2, 3, 0, 1] k)).rev) = ![0, 0, 1, 0] from funext (by decide)]
  have h10 : pairSum V G w.get x Φ (fun {_} π => HasPattern ![0, 1, 1, 0] π) = 0 := by
    have h' := pairSum_relabel w.get x hΦ
      (C := fun {_} π => HasPattern ![0, 1, 1, 0] π) (C' := fun {_} π => HasPattern ![0, 1, 1, 0] π)
      fun (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + w.length)) _ => by
        rw [hasPattern_relabel, show (fun k => ((![0, 1, 1, 0] : Fin 4 → Fin (0 + 2))
          (![2, 3, 0, 1] k)).rev) = ![0, 1, 1, 0] from funext (by decide)]
    linarith
  rw [Fintype.sum_prod_type] at h
  have h' : (∑ a : Fin 2, ∑ b : Fin 2,
      pairSum V G w.get x Φ fun {_} π => HasPattern ![0, 1, a, b] π) = 0 := h
  simp only [Fin.sum_univ_two, h00, h11, h10, zero_add, add_zero] at h'
  exact h'

end QuantisationTheory.BVBFV
