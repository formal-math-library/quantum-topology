/-
The length metric of a cube complex.
-/
import Canon.Topology.CubeComplex
import Canon.Lemmas.Geometry.Metric.GluedLength
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The length metric of a cube complex

The space of a cube complex carries the length metric in which every cube is a Euclidean cube with
sides of length `1`: the distance of two points is the infimum of the lengths of the strings of
points from one to the other in which any two consecutive points lie in one closed cube, each step
having the Euclidean length. Points in different components have infinite distance.

## Main definitions

* `CubeComplex.EuclideanCube n`: the cube `[0,1]ⁿ` with the Euclidean distance.
* `CubeComplex.LengthSpace K`: the space of the complex, with its length metric.
-/

noncomputable section

universe u

namespace CubeComplex

/-- The unit cube `[0,1]ⁿ` with the Euclidean distance. -/
abbrev EuclideanCube (n : ℕ) : Type := PiLp 2 fun _ : Fin n => unitInterval

/-- The square of the distance in the cube. -/
theorem EuclideanCube.sq_dist_eq {n : ℕ} (p q : EuclideanCube n) :
    dist p q ^ 2 = ∑ i, ((p i : ℝ) - q i) ^ 2 := by
  have hs : 0 ≤ ∑ i, ((p i : ℝ) - q i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [PiLp.dist_eq_sum (by norm_num)]
  simp only [Subtype.dist_eq, Real.dist_eq, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hs]

/-- Each coordinate is `1`-Lipschitz. -/
theorem EuclideanCube.abs_sub_le_dist {n : ℕ} (p q : EuclideanCube n) (i : Fin n) :
    |(p i : ℝ) - q i| ≤ dist p q := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [sq_dist_eq]
  exact Finset.single_le_sum (f := fun j => ((p j : ℝ) - q j) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The space of the cube complex `K`, to carry its length metric. -/
def LengthSpace (_ : CubeComplex X) : Type u := X

/-- The characteristic map of a cube, from the cube with the Euclidean distance. -/
def euclideanMap (e : Σ n, K.cell n) (p : EuclideanCube e.1) : K.LengthSpace :=
  K.map e.2 p.ofLp

/-- The length metric: the infimum of the lengths of the strings between two points, consecutive
points of a string lying in one closed cube. -/
instance lengthMetric : PseudoEMetricSpace K.LengthSpace :=
  Metric.Glued.pseudoEMetricSpace K.euclideanMap

end CubeComplex
