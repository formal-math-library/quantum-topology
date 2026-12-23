/-
The compactly supported Euler characteristic of the coordinate space.
-/
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerProduct
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The value of the coordinate space

The one-point compactification of `σ → ℝ` is the sphere of dimension `|σ|`, whose Euler
characteristic is `1 + (-1) ^ |σ|`; so the value of the whole space is `(-1) ^ |σ|`.

## Main results

* `SkeinStructure.Constructible.closedValue_univ`.
-/

open Set Metric AlgebraicTopology

namespace SkeinStructure.Constructible

variable {σ : Type} [Fintype σ]

/-- The coordinate space `σ → ℝ` has the value `(-1) ^ |σ|`. -/
theorem closedValue_univ : closedValue (univ : Set (σ → ℝ)) = (-1) ^ Fintype.card σ := by
  let e : OnePoint ↥(univ : Set (σ → ℝ)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card σ + 1))) 1 :=
    (Homeomorph.Set.univ (σ → ℝ)).onePointCongr.trans
      (onePointEquivSphereOfFinrankEq (by simp))
  have h := ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere
    (Fintype.card σ)).2
  rw [PlaneCurve.eulerCharacteristic_eq_one PUnit.{1}, one_mul,
    eulerCharacteristic_eq_of_homotopyEquiv (Homeomorph.punitProd _).toHomotopyEquiv] at h
  rw [closedValue, eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv, h]
  ring

end SkeinStructure.Constructible
