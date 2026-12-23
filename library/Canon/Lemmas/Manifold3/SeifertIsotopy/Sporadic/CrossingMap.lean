/-
The degree of a map to the circle along a loop, read off a lift.
-/
import Canon.Lemmas.Topology.BruschlinskyPairing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Degrees along loops from lifts

The Bruschlinsky degree of a circle-valued map on a loop is the winding of any lift of the
composite to the real line.

## Main results

* `Manifold3.SeifertIsotopy.loopDegree_eq_of_lift`
-/

open Real Bruschlinsky

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {Y : Type*} [TopologicalSpace Y]

/-- The winding of a map along a loop is read off a lift. -/
theorem loopDegree_eq_of_lift (f : C(Y, Circle)) {y : Y} (p : Path y y) (ℓ : C(unitInterval, ℝ))
    (hℓ : ∀ t, Circle.exp (ℓ t) = f (p t)) {k : ℤ} (hk : ℓ 1 = ℓ 0 + k * (2 * π)) :
    loopDegree y f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      Multiplicative.ofAdd k := by
  rw [loopDegree_apply]
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map f.continuous) ℓ hℓ k).2 hk

end Manifold3.SeifertIsotopy

end
