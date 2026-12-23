/-
The series that count discs of the standing cylinder.
-/
import Canon.Geometry.SkeinCount.Series
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.SkeinCount.Cylinder.Band

/-!
# The series of a disc

## Main definition

* `SkeinsOnBranes.Cylinder.coreSeries`: the series `W z⁻¹` times the boundary of the discs.
-/

noncomputable section

open Skein
open scoped Manifold ContDiff
open Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The Euler characteristic of the domain. -/
theorem smoothedEuler_discAt (q : ℝ × ℝ) : (discAt q).smoothedEuler = 1 := by
  have : ContractibleSpace Surface :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h : AlgebraicTopology.eulerCharacteristic Surface = 1 :=
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Surface
  exact (congrArg₂ (· - ·) h Finset.sum_empty).trans (sub_zero 1)

/-- The series `W z⁻¹` times the boundary of the discs. -/
def coreSeries (W : ℤ) : SeriesSpace (𝓡 3) space :=
  (HahnSeries.single (-1) (AddMonoidAlgebra.single 0 W) : LaurentSeries (FramingRing space)) •
    .link core

end SkeinsOnBranes.Cylinder
