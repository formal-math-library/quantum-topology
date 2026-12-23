import Canon.MelvinMorton.Symbol.Statements
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.MelvinMorton.SymbolValues

/-!
# The weight systems `S_MM` and `S_A` on the primitive space: proof

* `MelvinMorton.highestOrderSymbol_alexanderConwaySymbol_primitive_closedWheel_proved`: both
  weight systems vanish on the connected closed diagrams of degree `n` with fewer than `n` legs,
  and take the values `2` and `-2` on the wheels with an even number of spokes.
-/

namespace MelvinMorton

/-- The values of `S_MM` and `S_A` on the primitive space, proved.

Route: for `S_A` the proof of the source. The state sum formula of Exercise 32 to Chapter 6 is
`Jacobi.conwayWeight`, the functional on closed diagrams of `TangleDiagram.conwayState`; that it is
the symbol of the Alexander–Conway power series is
`MelvinMorton.alexanderConwaySymbol_eq_conwayWeight`, from the symbol of the coefficients of the
Conway polynomial on a chord diagram (Exercise 16 to Chapter 3,
`MelvinMorton.isSymbolAt_coeff_of_forall_isClosure`: `1` if doubling all the chords leaves one
curve, else `0`) and the value of the state sum on chord diagrams
(`Jacobi.conwayWeight_ofChordDiagram`). The value `-2` on the even wheels, a case of Exercise 32, is
`Jacobi.conwayWeight_closedWheel`. Section 14.1.5 (a connected diagram of degree `n` with fewer than
`n` legs has a vertex joined to no leg, and the state sum vanishes on a diagram with such a vertex,
by the bubble case and the lemma) is `Jacobi.conwayWeight_eq_zero_of_mem_primitiveFiltration`, with
`Jacobi.TangleDiagram.exists_forall_pair_inl` and
`Jacobi.TangleDiagram.conwayState_eq_zero_of_forall_pair_inl`.

Departures: for `S_MM` the source computes with the weight system of `sl₂` (Exercises 22, 24 and 26
to Chapter 6) and deduces the Melvin–Morton conjecture from the theorem; here the order is reversed.
The Melvin–Morton identity `MM · A = 1` for knots is
`MelvinMorton.closureValue_highestOrderPart_mul`, proved from the state sum of the coloured Jones
polynomial of a braid; hence `S_MM` is the inverse of `S_A` for the convolution product
(`MelvinMorton.highestOrderSymbol_eq_convInverse`, by `Vassiliev.isSymbolAt_convInverse`), which on
connected diagrams is `- S_A` (`Jacobi.convInverse_of_connected`), and both claims for `S_MM` follow
from those for `S_A`; the wheel is connected by `Jacobi.closedWheel_mem_primitiveFiltration`. In
Section 14.1.5 the lemma is proved by cancelling states in pairs on the state sum itself, not with
the state surfaces of Exercise 28. -/
theorem highestOrderSymbol_alexanderConwaySymbol_primitive_closedWheel_proved :
    (∀ n : ℕ, 1 ≤ n → ∀ p ∈ Jacobi.primitiveFiltration ℚ n (n - 1),
      highestOrderSymbol p = 0 ∧ alexanderConwaySymbol p = 0) ∧
    ∀ m : ℕ, 1 ≤ m →
      highestOrderSymbol (Jacobi.closedWheel ℚ (2 * m)) = 2 ∧
        alexanderConwaySymbol (Jacobi.closedWheel ℚ (2 * m)) = -2 := by
  refine ⟨fun n hn p hp => ?_, fun m hm => ?_⟩
  · have h0 := Jacobi.conwayWeight_eq_zero_of_mem_primitiveFiltration ℚ n hn p hp
    rw [highestOrderSymbol_of_mem_primitiveFiltration hp, alexanderConwaySymbol_eq_conwayWeight,
      h0, neg_zero]
    exact ⟨rfl, rfl⟩
  · have hw : Jacobi.closedWheel ℚ (2 * m) ∈ Jacobi.primitiveFiltration ℚ (2 * m) (2 * m) := by
      obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 1 := ⟨2 * m - 1, by omega⟩
      rw [hj]
      exact Jacobi.closedWheel_mem_primitiveFiltration ℚ j
    rw [highestOrderSymbol_of_mem_primitiveFiltration hw, alexanderConwaySymbol_eq_conwayWeight,
      Jacobi.conwayWeight_closedWheel ℚ m hm]
    norm_num

end MelvinMorton
