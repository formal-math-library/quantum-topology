import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# Tubes of straight runs between integer points

A finite list of straight runs between integer points has a tube in space of half width `1 / 8`:
the points which, in every coordinate, are nearer than that to a point of a run. The exterior of
the tube is taken in the three-sphere.

## Main definitions

* `Canon.RunTube.body`, `Canon.RunTube.tube`, `Canon.RunTube.exterior`.
* `Canon.RunTube.meetingPairs`: the ordered pairs of runs whose shadows meet, a measure of size.
-/

noncomputable section

namespace Canon.RunTube

/-- A straight run between two integer points. -/
abbrev Run : Type := (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)

/-- An integer point in space. -/
def spacePoint (p : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- A run parallel to one of the three axes. -/
def IsAxisParallel (r : Run) : Prop :=
  (r.1.1 = r.2.1 ∧ r.1.2.1 = r.2.2.1) ∨ (r.1.1 = r.2.1 ∧ r.1.2.2 = r.2.2.2) ∨
    (r.1.2.1 = r.2.2.1 ∧ r.1.2.2 = r.2.2.2)

/-- The points of the runs. -/
def body (R : List Run) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ r ∈ R, segment ℝ (spacePoint r.1) (spacePoint r.2)

/-- The open tube of half width `1 / 8` in every coordinate about the runs. -/
def tube (R : List Run) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ q ∈ body R, ∀ i, |x i - q i| < 1 / 8}

/-- The exterior of the tube in the three-sphere. -/
def exterior (R : List Run) : Set SphereThree := (toSphereThree '' tube R)ᶜ

/-- The shadows of two runs in the first two coordinates, as rectangles of integer corners, meet. -/
def ShadowsMeet (r s : Run) : Prop :=
  min r.1.1 r.2.1 ≤ max s.1.1 s.2.1 ∧ min s.1.1 s.2.1 ≤ max r.1.1 r.2.1 ∧
    min r.1.2.1 r.2.2.1 ≤ max s.1.2.1 s.2.2.1 ∧ min s.1.2.1 s.2.2.1 ≤ max r.1.2.1 r.2.2.1

instance : DecidableRel ShadowsMeet := fun r s => by unfold ShadowsMeet; infer_instance

/-- The ordered pairs of runs whose shadows meet. -/
def meetingPairs (R : List Run) : List (Run × Run) :=
  (R.product R).filter fun q => ShadowsMeet q.1 q.2

end Canon.RunTube

end
