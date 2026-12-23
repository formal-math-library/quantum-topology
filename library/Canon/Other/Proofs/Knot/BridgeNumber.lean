import Canon.Other.Proofs.Lemmas.Knot.MorsePosition

/-!
# The bridge number

The bridge number of a knot is the least number of maxima of the height on a Morse knot isotopic
to it. Every knot is isotopic to a Morse knot, so the minimum is over a non-empty set.
-/

noncomputable section

open Set

namespace Canon

namespace Knot

/-- The number of local maxima of the height on one turn of a knot.

-/
def numMaxima (K : Knot) : ℕ :=
  {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (Kontsevich.height ∘ K.curve) s}.ncard

/-- The bridge number: the least number of maxima of the height on the Morse knots isotopic to
the given one.

-/
def bridgeNumber (K : Knot) : ℕ :=
  sInf {n | ∃ L : Knot, K.1.IsIsotopic L.1 ∧ L.1.IsMorse ∧ L.numMaxima = n}

end Knot

end Canon
