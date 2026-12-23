/-
Straight patterns over truncated bridges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Truncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Straight patterns over truncated bridges

A surface in a truncated complex is straight when it avoids the short edges at the ends of the
truncated bridges and crosses every new lake from one long side to the other. Such a surface is
one of the complex before the truncation: its points on a long side are those of the bridge.

## Main definitions

* `PatternedComplex.Pattern.IsStraight`: straight patterns.

## Main results

* `PatternedComplex.Pattern.count_side`: the points on a long side are those of the bridge.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {E : Fin C.size → Bool}

/-- After a long edge of a new lake comes the short one. -/
theorem IsTruncatable.next_side (hE : C.IsTruncatable E) (h : {d // E d = true}) :
    (C.truncateSeamed hE).next (truncEquiv E (.side h)) = truncEquiv E (.across h) :=
  truncate_next hE (.side h)

/-- After a short edge of a new lake comes the other long one. -/
theorem IsTruncatable.next_across (hE : C.IsTruncatable E) (h : {d // E d = true}) :
    (C.truncateSeamed hE).next (truncEquiv E (.across h)) =
      truncEquiv E (.side ⟨C.flip h.1, (hE.flip h.1).trans h.2⟩) :=
  truncate_next hE (.across h)

namespace Pattern

/-- A pattern that avoids the short edges of the new lakes and joins in each only the two long
sides. -/
structure IsStraight (hE : C.IsTruncatable E) (P : (C.truncateSeamed hE).Pattern) : Prop where
  /-- The short edges are avoided. -/
  count_across : ∀ e, P.count (truncEquiv E (.across e)) = 0
  /-- An arc at a long side goes to the opposite one. -/
  arc_side : ∀ e : {d // E d = true}, ∀ p : Point P.count, p.1 = truncEquiv E (.side e) →
    (P.arc p).1 = truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)

variable {hE : C.IsTruncatable E} {P : (C.truncateSeamed hE).Pattern}

/-- A long side has the points of the bridge. -/
theorem count_side (e : {d // E d = true}) :
    P.count (truncEquiv E (.side e)) = P.count (truncEquiv E (.old e.1)) := by
  rw [← P.count_flip (truncEquiv E (.old e.1))]
  refine congrArg P.count ?_
  refine Eq.trans ?_ (truncate_flip hE (.old e.1)).symm
  simp only [truncFlip, dif_pos e.2]
  rfl

/-- A short edge has as many points seen from either side. -/
theorem count_back (e : {d // E d = true}) :
    P.count (truncEquiv E (.back e)) = P.count (truncEquiv E (.across e)) := by
  rw [← P.count_flip (truncEquiv E (.across e))]
  exact congrArg P.count (truncate_flip hE (.across e)).symm

/-- A straight pattern avoids the short edges seen from the old lakes as well. -/
theorem IsStraight.count_back (h : P.IsStraight hE) (e : {d // E d = true}) :
    P.count (truncEquiv E (.back e)) = 0 :=
  (Pattern.count_back e).trans (h.count_across e)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
