import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Mul

/-!
# The Kontsevich integral of zero-framed knots

The framed Kontsevich integral of a knot with self-linking number `w` is the unframed one, moved
into framed chord diagrams by the deframing embedding, times `exp (w Θ / 2)`. The final framed
integral divides it by the power of exponent `c / 2` of that of the zero-framed hump, `c` being the
number of critical points of the height.
-/

noncomputable section

namespace Canon

open FiniteType

/-- `J` is the final framed Kontsevich integral `I^fr (K) = Z^fr (K) / Z^fr (H) ^ (c / 2)` of the
Morse knot `K` with framing zero, `H` being the zero-framed hump and `c` the number of critical
points of the height on `K`. With self-linking number zero, `Z^fr` is the preliminary integral `Z`
taken in framed chord diagrams through the deframing embedding `p`.

-/
def Knot.IsZeroFramedFinalKontsevichIntegral (K : Knot) (J : CircleChordSeries ℂ) : Prop :=
  ∃ Z H : ∀ m, ChordSpace ℂ Skeleton.circle m,
    K.IsKontsevichIntegral Z ∧ Kontsevich.hump.IsKontsevichIntegral H ∧
      J * (UnframedCircleSeries.mk H).deframe ^ (K.numCriticalPoints / 2) =
        (UnframedCircleSeries.mk Z).deframe

end Canon
