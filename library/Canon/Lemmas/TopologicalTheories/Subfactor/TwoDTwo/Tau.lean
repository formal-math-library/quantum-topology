/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Graphs
import Canon.Lemmas.Subfactor.Connection.Scaled

/-!
# The two connections of dimension `φ` on the larger 2D2 graph

The even part of the 2D2 pair has two objects of dimension the golden ratio. Their connections
from the larger graph to itself have fifteen vertical edges each and real cells in `ℤ[√φ]`. The
second is the first one turned over by the exchange of the two arms of the graph, with the sign of
the cells changed once for each horizontal edge `{3, 9}` that is turned.

## Main definitions

* `FarTopology.Subfactor.TwoDTwo.endoData`: scaled data on the larger graph from a table.
* `FarTopology.Subfactor.TwoDTwo.tauData`, `sigmaData`: the two connections.
-/

open Subfactor

namespace FarTopology.Subfactor.TwoDTwo

/-- Scaled data of dimension `φ` from the larger graph to itself, with all scales one: the ends
of fifteen vertical edges and the cells. -/
noncomputable def endoData (up lo : Fin 15 → Fin 10) (cell : Fin 15 → Fin 15 → CellRing)
    (hcol : ∀ e, bigEven (lo e) = bigEven (up e))
    (hsymm : ∀ e e', cell e e' = cell e' e)
    (hsupp : ∀ e e', ¬ (bigAdjTable (up e) (up e') = true ∧ bigAdjTable (lo e) (lo e') = true) →
      cell e e' = 0)
    (hleft : ∀ e₁ e₂ d, up e₁ = up e₂ → bigAdjTable (lo e₁) d = true →
      bigAdjTable (lo e₂) d = true →
      (∑ e', if lo e' = d then cell e₁ e' * cell e₂ e' * (1 * bigWeight (up e')) else 0) *
        (1 * bigWeight (lo e₁)) = if e₁ = e₂ then 1 * 1 else 0)
    (hright : ∀ e₁ e₂ a, lo e₁ = lo e₂ → bigAdjTable a (up e₁) = true →
      bigAdjTable a (up e₂) = true →
      (∑ e, if up e = a then cell e e₁ * cell e e₂ * (1 * bigWeight (lo e)) else 0) *
        (1 * bigWeight (up e₁)) = if e₁ = e₂ then 1 * 1 else 0)
    (hsum : (∀ a, ∑ e, (if up e = a then bigWeight (lo e) else 0) = ⟨0, 0, 1, 0⟩ * bigWeight a) ∧
      ∀ b, ∑ e, (if lo e = b then bigWeight (up e) else 0) = ⟨0, 0, 1, 0⟩ * bigWeight b) :
    Connection.ScaledData value bigGraph bigGraph where
  E := Fin 15
  s := up
  t := lo
  start_iff e := by rw [show bigGraph.start (lo e) = (bigEven (lo e) = true) from rfl, hcol]
  S := cell
  Δ _ := 1
  νK := bigWeight
  νL := bigWeight
  k := 1
  Δ_pos _ := value_pos (by decide)
  νK_pos a := value_pos (by revert a; decide)
  νL_pos a := value_pos (by revert a; decide)
  k_pos := value_pos (by decide)
  symm := hsymm
  supp := hsupp
  hν e e' h _ := by
    have hc : bigEven (up e') = !bigEven (up e) :=
      (by decide : ∀ a b, bigAdjTable a b = true → bigEven b = !bigEven a) _ _ h
    change value (bigWeight (lo e')) * value (bigWeight (up e)) *
        ((colourFactor (bigEven (up e')) * value (bigWeight (up e'))) *
          (colourFactor (bigEven (lo e)) * value (bigWeight (lo e)))) =
      colourFactor (bigEven (up e)) * value (bigWeight (up e)) *
          (colourFactor (bigEven (lo e')) * value (bigWeight (lo e'))) *
        (value (bigWeight (lo e)) * value (bigWeight (up e')))
    rw [hcol e, hcol e', hc]
    ring
  left := hleft
  right := hright
  dim := value ⟨0, 0, 1, 0⟩
  dim_pos := value_pos (by decide)
  sum_μ_t a := by
    have h : ∀ e, (if up e = a then colourFactor (bigEven (lo e)) * value (bigWeight (lo e))
        else 0) =
        colourFactor (bigEven a) * value (if up e = a then bigWeight (lo e) else 0) :=
      fun e => by
        split_ifs with he
        · rw [hcol, he]
        · rw [map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun e _ => h e).trans ?_
    rw [← Finset.mul_sum, ← map_sum, hsum.1, map_mul]
    ring
  sum_μ_s b := by
    have h : ∀ e, (if lo e = b then colourFactor (bigEven (up e)) * value (bigWeight (up e))
        else 0) =
        colourFactor (bigEven b) * value (if lo e = b then bigWeight (up e) else 0) :=
      fun e => by
        split_ifs with he
        · rw [← hcol, he]
        · rw [map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun e _ => h e).trans ?_
    rw [← Finset.mul_sum, ← map_sum, hsum.2, map_mul]
    ring
  β_eq := rfl

/-- The upper ends of the edges of the first connection. -/
def tauUpper : Fin 15 → Fin 10 :=
  ![0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8, 8, 9]

/-- The lower ends of the edges of the first connection. -/
def tauLower : Fin 15 → Fin 10 :=
  ![2, 1, 3, 0, 2, 1, 4, 5, 4, 7, 6, 7, 8, 9, 8]

/-- The cells of the first connection without their scales. -/
def tauCell (e e' : Fin 15) : CellRing :=
  match e.1, e'.1 with
  | 1, 12 | 12, 1 =>
    ⟨-2, 0, 1, 0⟩
  | 4, 11 | 11, 4 =>
    ⟨-1, 0, 1, 0⟩
  | 6, 12 | 12, 6 =>
    ⟨0, -3, 0, 2⟩
  | 6, 13 | 13, 6 | 6, 14 | 14, 6 =>
    ⟨0, -2, 0, 1⟩
  | 0, 9 | 9, 0 | 3, 10 | 10, 3 =>
    ⟨0, -1, 0, 1⟩
  | 2, 13 | 13, 2 | 5, 14 | 14, 5 | 7, 12 | 12, 7 | 7, 14 | 14, 7 | 8, 12 | 12, 8 | 8, 13
  | 13, 8 =>
    ⟨0, 2, 0, -1⟩
  | 1, 9 | 9, 1 | 1, 10 | 10, 1 | 2, 9 | 9, 2 | 2, 11 | 11, 2 | 5, 10 | 10, 5 | 5, 11 | 11, 5 =>
    ⟨2, 0, -1, 0⟩
  | 1, 11 | 11, 1 =>
    ⟨3, 0, -2, 0⟩
  | _, _ => 0

/-- The first connection of dimension `φ`. -/
noncomputable def tauData : Connection.ScaledData value bigGraph bigGraph :=
  endoData tauUpper tauLower tauCell (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The exchange of the two arms of the larger graph. -/
def armSwap : Fin 10 → Fin 10 :=
  ![0, 1, 5, 4, 3, 2, 6, 8, 7, 9]

/-- The sign of a horizontal edge in the exchange of the arms. -/
def armSign (a b : Fin 10) : CellRing :=
  if (a = 3 ∧ b = 9) ∨ (a = 9 ∧ b = 3) then -1 else 1

/-- The upper ends of the edges of the second connection. -/
def sigmaUpper (e : Fin 15) : Fin 10 :=
  armSwap (tauUpper e)

/-- The lower ends of the edges of the second connection. -/
def sigmaLower (e : Fin 15) : Fin 10 :=
  armSwap (tauLower e)

/-- The cells of the second connection without their scales. -/
def sigmaCell (e e' : Fin 15) : CellRing :=
  armSign (sigmaUpper e) (sigmaUpper e') * armSign (tauLower e) (tauLower e') * tauCell e e'

/-- The second connection of dimension `φ`. -/
noncomputable def sigmaData : Connection.ScaledData value bigGraph bigGraph :=
  endoData sigmaUpper sigmaLower sigmaCell (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FarTopology.Subfactor.TwoDTwo
