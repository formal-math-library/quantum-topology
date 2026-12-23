/-
The extra coefficients of interpolating data at one time, as a perturbation.
-/
import Canon.InstantonFloer.Closed.Continuation

/-!
# The extra coefficients at one time

The bound of order zero of interpolating data says that the extra coefficients of each time are a
summable sequence for the weights of the first space, so an element of it.

## Main definitions

* `FarTopology.InstantonClosed.coeffElement H t`: the element.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The extra coefficients of interpolating data at a time, as an element of the first space. -/
def coeffElement (H : Homotopy P π P' π') (t : ℝ) : P.Element :=
  ⟨H.coeff t, show Summable fun i => P.weight i * |H.coeff t i| by
    obtain ⟨K, hK⟩ := H.coeff_bound 0
    simpa using (hK t).1⟩

end FarTopology.InstantonClosed
