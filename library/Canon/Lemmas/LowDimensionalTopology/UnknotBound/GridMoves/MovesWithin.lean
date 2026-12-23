/-
Counted sequences of grid moves with a bound on the grid number.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder

/-!
# Counted grid moves

A sequence of grid moves in which the commutations, the cyclic permutations and the
stabilisations and destabilisations are counted separately, no grid number on the way being above
a given one.  Each kind has its own cost in Reidemeister moves.

## Main definitions

* `LowDimensionalTopology.GridMoves.MovesWithin`

## Main results

* `LowDimensionalTopology.GridMoves.MovesWithin.trans`, `LowDimensionalTopology.GridMoves.MovesWithin.mono`
* `LowDimensionalTopology.GridMoves.MovesWithin.of_commutesWithin`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram

/-- The diagram `G'` is reached from `G` by at most `a` commutations, `b` cyclic permutations and
`c` stabilisations or destabilisations, through diagrams of grid number at most `N`. -/
inductive MovesWithin (N : ℕ) : ℕ → ℕ → ℕ → {n m : ℕ} → Diagram n → Diagram m → Prop
  | refl {n : ℕ} (a b c : ℕ) (hn : n ≤ N) (G : Diagram n) : MovesWithin N a b c G G
  | commutation {a b c n m : ℕ} {G H : Diagram n} {K : Diagram m} (h : G.IsCommutation H)
      (h' : MovesWithin N a b c H K) : MovesWithin N (a + 1) b c G K
  | cyclicPermutation {a b c n m : ℕ} {G H : Diagram n} {K : Diagram m}
      (h : G.IsCyclicPermutation H) (h' : MovesWithin N a b c H K) :
      MovesWithin N a (b + 1) c G K
  | stabilisation {a b c n m : ℕ} {G : Diagram n} {H : Diagram (n + 1)} {K : Diagram m}
      (h : G.IsStabilization H) (h' : MovesWithin N a b c H K) : MovesWithin N a b (c + 1) G K
  | destabilisation {a b c n m : ℕ} {G : Diagram (n + 1)} {H : Diagram n} {K : Diagram m}
      (h : H.IsStabilization G) (hn : n + 1 ≤ N) (h' : MovesWithin N a b c H K) :
      MovesWithin N a b (c + 1) G K

namespace MovesWithin

variable {N a b c a' b' c' n m l : ℕ} {G : Diagram n} {H : Diagram m} {K : Diagram l}

/-- Both ends have grid number at most `N`. -/
theorem le (h : MovesWithin N a b c G H) : n ≤ N ∧ m ≤ N := by
  induction h with
  | refl _ _ _ hn => exact ⟨hn, hn⟩
  | commutation _ _ ih => exact ih
  | cyclicPermutation _ _ ih => exact ih
  | stabilisation _ _ ih => exact ⟨by omega, ih.2⟩
  | destabilisation _ hn _ ih => exact ⟨hn, ih.2⟩

/-- Larger bounds on the numbers of moves. -/
theorem mono (h : MovesWithin N a b c G H) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    MovesWithin N a' b' c' G H := by
  induction h generalizing a' b' c' with
  | refl _ _ _ hn G => exact .refl _ _ _ hn G
  | commutation h _ ih =>
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a' ≠ 0)
    exact .commutation h (ih (by omega) hb hc)
  | cyclicPermutation h _ ih =>
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b' ≠ 0)
    exact .cyclicPermutation h (ih ha (by omega) hc)
  | stabilisation h _ ih =>
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c' ≠ 0)
    exact .stabilisation h (ih ha hb (by omega))
  | destabilisation h hn _ ih =>
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c' ≠ 0)
    exact .destabilisation h hn (ih ha hb (by omega))

/-- Two sequences of moves one after the other. -/
theorem trans (h : MovesWithin N a b c G H) (h' : MovesWithin N a' b' c' H K) :
    MovesWithin N (a + a') (b + b') (c + c') G K := by
  induction h with
  | refl => exact h'.mono (by omega) (by omega) (by omega)
  | commutation h _ ih => exact (MovesWithin.commutation h (ih h')).mono (by omega) le_rfl le_rfl
  | cyclicPermutation h _ ih =>
    exact (MovesWithin.cyclicPermutation h (ih h')).mono le_rfl (by omega) le_rfl
  | stabilisation h _ ih =>
    exact (MovesWithin.stabilisation h (ih h')).mono le_rfl le_rfl (by omega)
  | destabilisation h hn _ ih =>
    exact (MovesWithin.destabilisation h hn (ih h')).mono le_rfl le_rfl (by omega)

/-- A sequence of commutations. -/
theorem of_commutesWithin {G G' : Diagram n} (hn : n ≤ N) (h : CommutesWithin a G G') :
    MovesWithin N a 0 0 G G' := by
  induction h with
  | refl a G => exact .refl _ _ _ hn G
  | step h _ ih => exact .commutation h ih

/-- One cyclic permutation. -/
theorem of_isCyclicPermutation {G G' : Diagram n} (hn : n ≤ N) (h : G.IsCyclicPermutation G') :
    MovesWithin N 0 1 0 G G' :=
  .cyclicPermutation h (.refl _ _ _ hn G')

end MovesWithin

end LowDimensionalTopology.GridMoves
