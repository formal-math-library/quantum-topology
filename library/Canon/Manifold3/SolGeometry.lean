/-
Manifolds that carry Sol geometry.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Covering.Basic

/-!
# Sol geometry

Sol is the space `ℝ³` of points `(x, y, t)` with the Riemannian metric
`e^{-2t} dx² + e^{2t} dy² + dt²`; it is left invariant for the group law
`(x, y, t) (x', y', t') = (x + e^t x', y + e^{-t} y', t + t')`.  A space carries Sol geometry
when it is the quotient of Sol by a group of isometries that acts as the deck group of the
projection.

## Main definitions

* `Manifold3.IsSolIsometry φ`: the map `φ` is an isometry of Sol.
* `Manifold3.HasSolGeometry X`: the space `X` is a quotient of Sol by isometries.
-/

open scoped ContDiff

noncomputable section

namespace Manifold3

/-- The square of the length in Sol of the tangent vector `v` at the point `p`: the quadratic form
`e^{-2t} dx² + e^{2t} dy² + dt²`. -/
def solNormSq (p v : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (-2 * p.2.2) * v.1 ^ 2 + Real.exp (2 * p.2.2) * v.2.1 ^ 2 + v.2.2 ^ 2

/-- The map `φ` of `ℝ³` is an **isometry of Sol**: a smooth bijection whose differential keeps the
length of every tangent vector in the metric `e^{-2t} dx² + e^{2t} dy² + dt²`.

Original citation: Scott, The geometries of 3-manifolds.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Sections 12.7.1 (metric)
and 12.1 (geometric structure) (after Scott, 1983)
Convention: points are `(x, y, t)`; the plane of `(x, y)` expands at rate `e^t` along `x` and contracts along `y` under a translation by `t`; the inverse of such a map is smooth as its differential is injective. -/
def IsSolIsometry (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ Function.Bijective φ ∧
    ∀ p v, solNormSq (φ p) (fderiv ℝ φ p v) = solNormSq p v

/-- The map `p` is the projection of Sol onto a quotient by isometries: a covering map onto `X`
such that any two points with the same image differ by an isometry of Sol that keeps `p`. -/
def IsSolProjection {X : Type*} [TopologicalSpace X] (p : ℝ × ℝ × ℝ → X) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧
    ∀ a b, p a = p b → ∃ φ, IsSolIsometry φ ∧ p ∘ φ = p ∧ φ a = b

/-- The space `X` **carries Sol geometry**: it is the quotient of Sol by a group of isometries
acting freely and properly discontinuously, that is, some covering map from Sol onto `X` has
isometries of Sol as deck transformations, transitive on each fibre.

Original citation: Scott, The geometries of 3-manifolds.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Sections 12.7.1 (metric)
and 12.1 (geometric structure) (after Scott, 1983)
See more: funar-torus-bundles-not p.4
Convention: the geometry is complete, that is, a quotient of Sol itself; as Sol is simply connected all deck transformations are then isometries. -/
def HasSolGeometry (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ p : ℝ × ℝ × ℝ → X, IsSolProjection p

end Manifold3
