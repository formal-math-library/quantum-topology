/-
Vacua of the Seiberg-Witten equations for a field of any length.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Vacua of a field that may vanish

For a large perturbation `r v` the solutions are near vacua, off small sets.  If the field `v` does
not have length one, a vacuum is a connection with a harmonic spinor whose vector is `v`.  Off the
zeros of `v` two vacua differ by a gauge transformation, so what is gauge invariant depends on the
frame and on `v` only.

## Main definitions

* `SeibergWitten.LargeField.IsVacuumAt`: the vacua near a point.
* `SeibergWitten.LargeField.IsVacuumData`: their curvature, and the products of the spinor with its
  derivatives.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ)

/-- Near the point `y` the spinor of the smooth pair `x` has the vector `v`, and it solves the Dirac
equation. -/
structure IsVacuumAt (x : MonopoleFloer.Field Y) (y : Y) : Prop where
  isSmoothField : IsSmoothField x
  spinorVector_eq : ∀ᶠ z in 𝓝 y, spinorVector (direction he u z) (x.2 z) = v z
  dirac_eq_zero : ∀ᶠ z in 𝓝 y, dirac he u z (x.1 z) (x.2 z) (fun i => frameDeriv e i x.2 z) = 0

/-- Off the zeros of `v` the vacua have the curvature `A`, and `τ y j k` is the product of the spinor
with `e k` times its derivative along `e j`. -/
structure IsVacuumData (A : Y → Fin 3 → ℝ) (τ : Y → Fin 3 → Fin 3 → ℝ) : Prop where
  starCurvature_eq {x : MonopoleFloer.Field Y} {y : Y} (hy : v y ≠ 0) (hx : IsVacuumAt he u v x y) :
    starCurvature he u x.1 y = A y
  inner_eq {x : MonopoleFloer.Field Y} {y : Y} (hy : v y ≠ 0) (hx : IsVacuumAt he u v x y)
    (j k : Fin 3) : ⟪x.2 y, imQ (Pi.single k 1) *
      spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j⟫ = τ y j k

end SeibergWitten.LargeField
