/-
The degree of a spinor without zeros on a three-manifold.
-/
import Canon.InstantonFloer.Closed.Grading

/-!
# The degree of a spinor

Spinors on a framed three-manifold are functions with values in the quaternions.  A spinor without
zeros gives a map to the three-sphere.  For two such spinors the spectral flow between the Hessians
of the functional of Chern, Simons and Dirac at large multiples of them is the difference of the
degrees of these maps.

## Main definition

* `SeibergWitten.SpinorFlow.spinorDegree e φ`: the degree.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- The degree of the map to the three-sphere that a spinor without zeros gives. -/
def spinorDegree (e : InstantonFloer.Closed.OrientedFrame o) (φ : M → ℍ[ℝ]) : ℝ :=
  InstantonFloer.Closed.gaugeDegree e fun y => ‖φ y‖⁻¹ • φ y

end SeibergWitten.SpinorFlow
