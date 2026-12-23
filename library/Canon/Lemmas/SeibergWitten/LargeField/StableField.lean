/-
The unit fields of stable Hamiltonian structures.
-/
import Canon.Lemmas.Manifold.FrameHodge.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Unit fields of stable Hamiltonian structures

A stable Hamiltonian structure on a three-manifold is a one-form `a` and a closed two-form `w` with
`a ∧ w > 0`, such that `da` is a multiple of `w`. In a metric for which `w` is the Hodge dual of `a`
the field `v` dual to `a` has length one and no divergence. We need no more of it, so `a` may be changed
where only `w` matters.

## Main definitions

* `SeibergWitten.LargeField.IsStableField`: these fields.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The components in an orthonormal frame of a smooth unit field without divergence. -/
structure IsStableField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : Y → Fin 3 → ℝ) : Prop where
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v
  dotProduct_self (y : Y) : v y ⬝ᵥ v y = 1
  codifferential_eq_zero (y : Y) : FrameHodge.codifferential he (fun k x => v x k) y = 0

end SeibergWitten.LargeField
