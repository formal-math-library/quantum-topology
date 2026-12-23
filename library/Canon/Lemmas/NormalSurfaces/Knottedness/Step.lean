/-
One step of the hierarchy in the certificate of knottedness.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge

/-!
# One step

A step cuts a complex along a doubled surface, so that all sheets are two-sided, and purges it.

## Main definitions

* `PatternedComplex.IsStep`: the complexes obtained in one step.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

/-- **`C'` is obtained from `C` in one step**: a purge of the cut along the double of a surface. -/
def IsStep (C C' : PatternedComplex) : Prop :=
  ∃ (R : C.Carrier) (w : Point R.count → ℕ) (hs : R.SolvesMatching fun p => 2 * w p),
    (C.cut (Carrier.blow hs)).IsPurge C'

end NormalSurfaces.Knottedness.PatternedComplex
