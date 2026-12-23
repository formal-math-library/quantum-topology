import Canon.Other.Proofs.FiniteType.Skeleton

/-!
# Adding a circle to a skeleton
-/

namespace Canon.FiniteType

/-- The skeleton with one more circle: the new circle gets the last number among the circles and
the intervals keep theirs. The symmetrisation maps take values on such skeletons. -/
abbrev Skeleton.addCircle (X : Skeleton) : Skeleton :=
  ⟨X.numCircles + 1, X.numIntervals⟩

end Canon.FiniteType
