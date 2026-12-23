/-
The period of the degrees of gauge equivalent pairs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum

/-!
# The period of the degrees

The degree of a pair changes under gauge transformations, by multiples of a number that depends on
the spin-c structure only.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegreePeriod D N`: the changes are multiples of `N`.
-/

open MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The degrees of gauge equivalent pairs differ by multiples of `N`. -/
def HasDegreePeriod (D : SliceDatum) (N : ℕ) : Prop :=
  ∀ x k l g, IsSmoothField x → g ∈ gaugeGroup D.Slice → D.HasDegree x k →
    D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l → (N : ℤ) ∣ k - l

end FurtherProofs.MonopoleKnot.SliceDatum
