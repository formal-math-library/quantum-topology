/-
The Euler characteristic of a product with the circle.
-/
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Products with the circle

The product of the circle with a space of finite homology type has Euler characteristic zero.

## Main results

* `Manifold.eulerCharacteristic_circle_prod_eq_zero`
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Manifold

/-- A product of the circle with a space of finite homology type has Euler characteristic
zero. -/
theorem eulerCharacteristic_circle_prod_eq_zero {X : Type} [TopologicalSpace X] {N : ℕ}
    (h : IsHomologyFinite X N) :
    IsHomologyFinite (Circle × X) (N + 2) ∧ eulerCharacteristic (Circle × X) = 0 := by
  obtain ⟨h1, h2⟩ := h.prod_sphere 1
  let e : Circle × X ≃ₜ X × sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
    (Homeomorph.prodComm Circle X).trans
      ((Homeomorph.refl X).prodCongr Circle.homeomorphEuclideanSphere)
  refine ⟨h1.of_homotopyEquiv e.toHomotopyEquiv, ?_⟩
  rw [eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv, h2]
  norm_num

end Manifold

end
