import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Euclidean plane

An abbreviation for the plane in the coordinates in which surfaces and triangles are written.
-/

namespace Port

/-- The plane with its two standard coordinates. -/
abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)

end Port
