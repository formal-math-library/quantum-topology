/-
The Kontsevich integral of a framed Morse knot.
-/
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.FramedLinkInvariant

/-!
# The integral of a framed knot that is already in Morse position

`Kontsevich.framedLinkIntegral` reads a framed link on a Morse link isotopic to it; on a framed
Morse link it is the final framed integral of the link itself.

## Main results

* `SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse`
-/

open scoped Manifold

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich

/-- On a framed Morse link the integral is the final framed integral of the link itself. -/
theorem framedLinkIntegral_mk_of_isMorse {k : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.IsMorse) (w : Fin k → ℤ) :
    framedLinkIntegral ⟨L, w⟩ = finalFramedIntegral L w :=
  (finalFramedIntegral_eq_of_isotopic_of_isMorse hL (framedLinkIntegral.morsePosition ⟨L, w⟩).2.2
    (framedLinkIntegral.morsePosition ⟨L, w⟩).2.1 w).symm

end SkeinStructure.LoopExpansion

end
