/-
The coloured Jones polynomials of a closed braid with one colour.
-/
import Canon.ColoredJones.BraidJonesFunction
import Canon.Lemmas.ColoredJones.OneColour

/-!
# Quantum traces of braids with one colour

The function of a braid in one variable for each cycle of its permutation gives, at equal colours,
the framed coloured Jones polynomial of the closed braid.

## Main results

* `SharedLemmasB.BraidTraces.braidJonesFunction_const`: the value at equal colours.
-/

namespace SharedLemmasB.BraidTraces

/-- At equal colours the function of a braid is the framed coloured Jones polynomial. -/
theorem braidJonesFunction_const (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    ColoredJones.braidJonesFunction w (fun _ => N) = ColoredJones.framed N m w :=
  ColoredJones.quantumTrace_const_eq_framed N m w

end SharedLemmasB.BraidTraces
