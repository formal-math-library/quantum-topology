import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.FiniteType.UnframedCircleAlgebra

/-!
# The final and the renormalised Kontsevich integral

The preliminary integral changes by a factor `Z(H)` when a hump is added to a knot. Dividing it by
`Z(H)^(c/2)`, where `c` is the number of critical points of the height, gives the final integral;
dividing by `Z(H)^(c/2 - 1)` gives the renormalised one, which is the final one times `Z(H)`. The
division takes place in the completed algebra of chord diagrams on the circle, where series
starting with the empty circle are invertible.
-/

noncomputable section

namespace Canon

open FiniteType

/-- `I` is the final Kontsevich integral of the Morse knot `K`: the preliminary integral of `K`
divided by the power of exponent `c / 2` of that of the hump, `c` being the number of critical
points of the height on `K`.

-/
def Knot.IsFinalKontsevichIntegral (K : Knot) (I : UnframedCircleSeries ℂ) : Prop :=
  ∃ Z H : ∀ m, ChordSpace ℂ Skeleton.circle m,
    K.IsKontsevichIntegral Z ∧ Kontsevich.hump.IsKontsevichIntegral H ∧
      I * UnframedCircleSeries.mk H ^ (K.numCriticalPoints / 2) = UnframedCircleSeries.mk Z

/-- `Zt` is the renormalised Kontsevich integral of the Morse knot `K`: the preliminary integral
of `K` divided by the power of exponent `c / 2 - 1` of that of the hump.

-/
def Knot.IsRenormalizedKontsevichIntegral (K : Knot) (Zt : UnframedCircleSeries ℂ) : Prop :=
  ∃ Z H : ∀ m, ChordSpace ℂ Skeleton.circle m,
    K.IsKontsevichIntegral Z ∧ Kontsevich.hump.IsKontsevichIntegral H ∧
      Zt * UnframedCircleSeries.mk H ^ (K.numCriticalPoints / 2 - 1) = UnframedCircleSeries.mk Z

end Canon
