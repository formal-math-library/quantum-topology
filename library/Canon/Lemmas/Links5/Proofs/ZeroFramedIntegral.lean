/-
The value at framing zero in the proofs is the combinatorial integral with framing zero.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed
import Canon.Published5.ZeroFramedIntegral

/-!
# The combinatorial integral with framing zero

The proofs on the loop expansion correct the normalised integral of a diagram to framing zero with
a series `exp (-w Θ / 2)` of their own.  The result is the official integral with framing zero.

## Main results

* `Links5.zeroFramedValue_eq`: the two corrected integrals are equal.
-/

open Kontsevich StrandChord

namespace Links5

/-- The value at framing zero in the proofs is the official integral with framing zero. -/
theorem zeroFramedValue_eq {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (D : ParenthesizedDiagram k) (Φ : CompletedChordAlgebra R (Fin 3)) :
    SkeinStructure.LoopExpansion.zeroFramedValue D Φ = Published5.zeroFramedIntegral D Φ :=
  rfl

end Links5
