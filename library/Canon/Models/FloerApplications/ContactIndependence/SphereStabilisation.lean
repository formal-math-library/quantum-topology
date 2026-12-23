/-
The generators and the discs of the stabilised diagram of the three-sphere.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerTheory.StabilisedVertexValues

/-!
# The stabilised diagram of the sphere

The stabilised diagram of the three-sphere is a torus with two circles that cross in one point.  No
disc is counted there, and the crossing has the one `Spin^c` structure of the sphere.

## Main results

* `FarFloer.ContactIndependence.count_stabilised_eq_zero`: no disc is counted.
* `FarFloer.ContactIndependence.crossing_mem_spinGenerators`: the crossing is a generator.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.StabilisationExample (baseSphere stabilisedBase)

noncomputable section

namespace FarFloer.ContactIndependence

/-- On the stabilised diagram of the sphere no class is counted in the differential over the
integers. -/
theorem count_stabilised_eq_zero (x y : stabilisedBase.Generator)
    (w : WhitneyClass (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper))
      x.1 y.1 → Set C(Metric.closedBall (0 : ℂ) 1, stabilisedBase.SymProduct) → ℤ) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) stabilisedBase.basepoint StabilisedVertex.path
      (x.1 : stabilisedBase.SymProduct) y.1 w n = 0 := by
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      FloerTheory.StabilisedVertexValues.not_hasClassMaslovIndex_one x y φ ((h.1 1).2 rfl)

/-- Each class of the sphere is that of the crossing on the stabilised diagram. -/
theorem crossing_mem_spinGenerators (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (y : stabilisedBase.Generator) : y ∈ stabilisedBase.spinGenerators s := by
  obtain ⟨-, ⟨z⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  rw [show y = z.1 from Subtype.ext ((StabilisedVertex.coe_generator y).trans
    (StabilisedVertex.coe_generator z.1).symm)]
  exact z.2

end FarFloer.ContactIndependence

end
