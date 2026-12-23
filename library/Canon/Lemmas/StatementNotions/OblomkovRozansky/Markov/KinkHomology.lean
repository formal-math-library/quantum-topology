/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingStep
import Canon.Lemmas.OblomkovRozansky.Markov.FlattenLeft
import Canon.Lemmas.OblomkovRozansky.Markov.UnitBase
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.CrossingProjects

/-!
# The homology of a kink on the last strands

A word of rank `m + 1` followed by the crossing of the last two of `m + 2` strands has the homology
of the word, with the degrees raised by amounts that are computed here.  A negative kink raises
the exterior degree by one and changes the parity; a positive one keeps both and raises `t` by one.
Both raise `q` by `2 m + 3`.

## Main results

* `OblomkovRozansky.Markov.homology_positiveKink`, `OblomkovRozansky.Markov.homology_negativeKink`.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky.Markov

variable {m : ℕ} {U : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1))}
  {P N : Fin (m + 1 - 1) →
    MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1))}
  {U' : MixedFactorization (configurationSpace (m + 1 + 1) 2) (potential (m + 1 + 1))}
  {P' N' : Fin (m + 1) →
    MixedFactorization (configurationSpace (m + 1 + 1) 2) (potential (m + 1 + 1))}
  (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
  (hN : ∀ i, IsNegativeCrossing i (N i)) (hU' : IsUnitFactorization U')
  (hP' : ∀ i, IsPositiveCrossing (n := m + 1 + 1) i (P' i))
  (hN' : ∀ i, IsNegativeCrossing (n := m + 1 + 1) i (N' i))
  (w : List (Fin (m + 1 - 1) × Bool))

include hU hP hN hU' hP' hN'

/-- A positive kink: exterior degree `0`, degree `q^(2 m + 3) t` and even parity. -/
theorem homology_positiveKink :
    let w' : List (Fin (m + 1) × Bool) :=
      w.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(⟨m, by omega⟩, true)]
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology (n := m + 1 + 1) U' P' N' w' (k + 0) (q + (2 * m + 3)) (t + 1)
          (ε + 0) ≃ₗ[ℂ] BraidHomology U P N w k q t ε)) :=
  (braidHomology_stabilised_of_steps (Nat.succ_pos m) hU hP hN hU' hP' hN' (canUnfoldLeft (m + 1))
    (isBlockInduced_unit hU' hU) (fun i => agree_of_isPositiveCrossing (hP i) (hP' _))
    (fun i => agree_of_isNegativeCrossing (hN i) (hN' _)) true
    (projects_of_isPositiveCrossing rfl (hP' ⟨0, Nat.succ_pos m⟩)) w).1

/-- A negative kink: exterior degree `1`, degree `q^(2 m + 3)` and odd parity. -/
theorem homology_negativeKink :
    let w' : List (Fin (m + 1) × Bool) :=
      w.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(⟨m, by omega⟩, false)]
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology (n := m + 1 + 1) U' P' N' w' (k + 1) (q + (2 * m + 3)) (t + 0)
          (ε + 1) ≃ₗ[ℂ] BraidHomology U P N w k q t ε)) ∧
      ∀ k < 1, ∀ (q t : ℤ) (ε : ZMod 2),
        Subsingleton (BraidHomology (n := m + 1 + 1) U' P' N' w' k q t ε) :=
  braidHomology_stabilised_of_steps (Nat.succ_pos m) hU hP hN hU' hP' hN' (canUnfoldLeft (m + 1))
    (isBlockInduced_unit hU' hU) (fun i => agree_of_isPositiveCrossing (hP i) (hP' _))
    (fun i => agree_of_isNegativeCrossing (hN i) (hN' _)) false
    (projects_of_isNegativeCrossing rfl (hN' ⟨0, Nat.succ_pos m⟩)) w

end OblomkovRozansky.Markov

end
