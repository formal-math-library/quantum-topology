/-
Smooth handlebodies in a smooth three-manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth handlebodies

The standard smooth handlebody of genus `g` is the compact domain of `ℝ³` lying between the two
sheets of the standard closed surface of genus `g`: a thickening of the unit disc with `g` round
holes whose thickness tends to zero at the rim, so that its boundary has no corners.  In genus
zero it is the closed unit ball.

A subset of a smooth three-manifold is a smooth handlebody of genus `g` when it is the image of
this domain under a map which is a local diffeomorphism at each of its points and is injective on
it; such a map is a diffeomorphism of some open neighbourhood of the domain onto an open subset
of the manifold.

## Main definitions

* `Manifold3.smoothHandlebody g`: the standard smooth handlebody of genus `g`.
* `Manifold3.IsSmoothHandlebody g H`: the subset `H` is an embedded smooth handlebody of genus
  `g`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The standard smooth handlebody of genus `g`, the compact domain in `ℝ³` of the points
`(x, y, z)` with `z² ≤ (1 - x² - y²) · ∏_{i < g} ((x - cᵢ)² + y² - r²)`, where
`cᵢ = -1 + (2 i + 1) / g` and `r = 1 / (3 g)`.  The right-hand side is nonnegative exactly on the
unit disc with the `g` open discs of radius `r` about the `cᵢ` removed.  The boundary is the smooth
surface where equality holds, of genus `g`; for `g = 0` the domain is the closed unit ball and for
`g = 1` it is a solid torus.

See more: standard textbooks
Convention: one domain in `ℝ³` with smooth boundary is fixed as the model of a genus `g` handlebody, in place of a boundary connected sum of `g` solid tori or a regular neighbourhood of a graph, to which it is diffeomorphic. -/
def smoothHandlebody (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) *
    ∏ i : Fin g, ((q 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q 1 ^ 2 - (1 / (3 * (g : ℝ))) ^ 2)}

/-- The subset `H` of the smooth three-manifold `M`, a Hausdorff space with a smooth atlas modelled
on `ℝ³`, is a smoothly embedded handlebody of genus `g`: some map `f : ℝ³ → M` carries the standard
smooth handlebody of genus `g` onto `H`, injectively, and is a smooth local diffeomorphism at each
point of the standard handlebody.  So `H` is a compact three-dimensional submanifold with smooth
boundary, diffeomorphic to the standard handlebody.

See more: standard textbooks
Convention: the diffeomorphism of the standard handlebody onto `H` is given with an extension to a neighbourhood, which a smooth embedding of a compact domain into a boundaryless manifold of the same dimension always has; only the values of `f` near the standard handlebody matter. -/
def IsSmoothHandlebody {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] (g : ℕ) (H : Set M) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 3) → M,
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g) ∧
      Set.InjOn f (smoothHandlebody g) ∧ f '' smoothHandlebody g = H

end Manifold3
