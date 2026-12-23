/-
Heights of the two copies of a surface cut beside a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation

/-!
# Heights beside a band disc

Cut a two-sided surface along itself: each curve has an upper and a lower copy. A height gives
each copy an integer, with which the parallel of a band disc and the surface together have zero
class. Along the surface a height changes only at the sheet above the frontier, on the copy that
faces the strips, and there by the membership in the disc.

## Main definitions

* `PatternedComplex.Pattern.lowerGap`: the gap on the lower side of a point.
* `PatternedComplex.Pattern.IsBesideFrontier`, `PatternedComplex.Pattern.IsHeight`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A I : Point P.count → Prop)

/-- The gap on the lower side of a point. -/
def lowerGap (p : Point P.count) : Place P.count :=
  P.upperGap (fun q => !s q) p

/-- The gap is the upper gap of another point at which a frontier side ends, seen from one of
its two regions. -/
def IsBesideFrontier (v : Point P.count) (x : Place P.count) : Prop :=
  ∃ f, f ≠ v ∧ P.upperGap s f = x ∧
    ((A f ∧ ¬ I f) ∨ (A (P.gluePoint f) ∧ ¬ I (P.gluePoint f)))

open Classical in
/-- Heights of the upper and of the lower copies of the curves beside a band disc. -/
structure IsHeight (up low : Point P.count → ℤ) : Prop where
  /-- The upper copy of a curve has one height. -/
  up_arc : ∀ p, up (P.arc p) = up p
  /-- Seen from the other side of its edge too. -/
  up_flip : ∀ p, up (P.flipPoint p) = up p
  /-- The lower copy of a curve has one height. -/
  low_arc : ∀ p, low (P.arc p) = low p
  /-- Seen from the other side of its edge too. -/
  low_flip : ∀ p, low (P.flipPoint p) = low p
  /-- The upper height is kept across sides, except where it faces frontier sides. -/
  up_glue : ∀ p, ¬ P.IsBesideFrontier s A I p (P.upperGap s p) →
    up (P.gluePoint p) = up p
  /-- The lower height is kept across sides, except where it faces frontier sides. -/
  low_glue : ∀ p, ¬ P.IsBesideFrontier s A I p (P.lowerGap s p) →
    low (P.gluePoint p) = low p
  /-- Two sheets facing each other at the rim: their heights with the disc added are the same. -/
  up_above : ∀ p q, P.IsCutRim A I p → q ≠ p → P.upperGap s q = P.upperGap s p →
    up q + (if A q then 1 else 0) = up p + if A p then 1 else 0
  /-- A sheet turning its lower copy to the disc at its rim. -/
  low_above : ∀ p q, P.IsCutRim A I p → P.lowerGap s q = P.upperGap s p →
    low q = up p + if A p then 1 else 0
  /-- The disc and the surface weighted by the difference of the heights have zero class. -/
  isNull : C.IsNull fun d => ∑ i : Fin (P.count d),
    sideSign (s ⟨d, i⟩) * ((if A ⟨d, i⟩ then 1 else 0) + up ⟨d, i⟩ - low ⟨d, i⟩)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
