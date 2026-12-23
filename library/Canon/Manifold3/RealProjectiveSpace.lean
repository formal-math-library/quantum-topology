import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Real projective three-space

Real projective three-space `RP³` is the quotient of the sphere `S³` by the antipodal map
`x ↦ -x`; it is the lens space `L(2, 1)`. The quotient is a smooth manifold, and the projection
of the sphere is a local diffeomorphism onto it whose fibres are the pairs of antipodal points.

## Main definition

* `Manifold3.IsRealProjectiveSpace I M`: the smooth manifold `M`, modelled on `I`, is real
  projective three-space.

The sphere `S³` is the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` of `ℝ⁴`, with
its manifold structure modelled on `ℝ³`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The smooth manifold `M`, modelled on `I`, is **real projective three-space** `RP³`, the
quotient of the sphere `S³` by the antipodal map: there is a map of the unit sphere of `ℝ⁴` onto
`M` which is a local diffeomorphism and under which two points have the same image exactly when
they are equal or opposite.

Such a map identifies `M` with the quotient of the sphere by `x ↦ -x`, as a topological space and
as a smooth manifold, so any two manifolds with this property are diffeomorphic.

Convention: `RP³` is a smooth manifold given up to diffeomorphism, so this is a property of a smooth manifold `M`: the sphere `S³` of `ℝ⁴` maps onto `M` by a smooth local diffeomorphism with the pairs `{x, -x}` as fibres, which makes `M` the quotient of `S³` by the antipodal map.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.95.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §6.8, Example (3) after Proposition 6.32 ;
przytycki-skein-modules-handbook p.36; Cohen, Bundles, Manifolds, and Homotopy; Møller, From
singular chains to Alexander Duality, 1.77 -/
def IsRealProjectiveSpace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : Prop :=
  ∃ π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
    IsLocalDiffeomorph (𝓡 3) I ∞ π ∧ Function.Surjective π ∧ ∀ x y, π x = π y ↔ x = y ∨ x = -y

end Manifold3
