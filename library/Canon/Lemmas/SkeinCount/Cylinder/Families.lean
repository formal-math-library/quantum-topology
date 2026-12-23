/-
Sums over families of discs of the standing cylinder.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.Cylinder.DiscFamily

/-!
# Sums over families of discs

A skein-valued count belongs to an adequate scheme.  Finitely many discs have a sum of this kind for
all parameters and weights; where the scheme is adequate, the sum is the count.

## Main definitions and results

* `SkeinsOnBranes.Cylinder.DiscScheme.IsSkeinCount`: the sum over the discs of a parameter.
* `SkeinsOnBranes.Cylinder.DiscScheme.IsSkeinCount.of_isAdequate`: it is the skein-valued count.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The schemes of stable maps to the standing cylinder of the class of its discs. -/
abbrev DiscScheme : Type 2 :=
  PerturbationScheme.{1} standing (flatDiscClass 0)

/-- The scheme whose holomorphic maps are those that the parameter selects from the family. -/
abbrev DiscFamily.scheme (D : DiscFamily) : DiscScheme where
  Point := D.Point
  curve := D.map
  isCurveAt := D.isCurveAt_map
  existsUnique := D.existsUnique_map
  hasCurveTopology := D.hasCurveTopology_map
  Param := D.Param
  pathConnected := D.pathConnected
  time := D.time
  continuous_time := D.continuous_time
  moduli l := D.point '' D.moduli l
  isCurveAt_time := D.isCurveAt_time_map

namespace DiscScheme

variable {S : DiscScheme} {R : Set S.Param} {w : S.IntegralWeights} {l : S.Param}
  {x : CompletedSkein standing.orientation}

variable (S R w l x) in
/-- The element `x` is the sum over the discs of the parameter `l` in `R`.  The weights and the set
`R` need not be adequate. -/
def IsSkeinCount : Prop :=
  l ∈ R ∧ S.IsSum w l x

/-- In an adequate scheme the sum is the skein-valued count. -/
theorem IsSkeinCount.of_isAdequate (h : S.IsSkeinCount R w l x)
    (hS : PerturbationScheme.IsAdequate S R w) : PerturbationScheme.IsSkeinCount S R w l x :=
  ⟨hS, h⟩

end DiscScheme

end SkeinsOnBranes.Cylinder
