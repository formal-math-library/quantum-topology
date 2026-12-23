import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Critical points of real functions on manifolds

For a real function `f` on a manifold `M` modelled on `I : ModelWithCorners ℝ E H` (boundary and
corners allowed, any dimension) we define critical points, non-degenerate critical points and the
index, the local ingredients of Morse theory.

## Main definitions

* `Manifold.IsCriticalPoint I f x`: `f` is differentiable at `x` with zero differential.
* `Manifold.chartHessianB I f x`: the second derivative of `f` at `x`, read in the preferred chart
  at `x`, as a bilinear form on the model vector space `E`.
* `Manifold.boundaryDirections I x`: the directions tangent to the boundary at `x`, read in the
  preferred chart at `x`.
* `Manifold.IsNondegenerateCriticalPointB I f x`: `x` is an interior critical point of `f` at
  which this bilinear form is non-degenerate; the manifold is of class `C^2` and finite
  dimensional.
* `Manifold.morseIndexB I f x`: the index of `f` at `x`, the number of negative eigenvalues of
  this bilinear form; at a boundary point, of its restriction to the directions tangent to the
  boundary.
-/

open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The point `x` is a critical point of `f : M → ℝ`: the function `f` is differentiable at `x`
and its differential `mfderiv I 𝓘(ℝ, ℝ) f x` at `x` is zero. -/
def IsCriticalPoint (f : M → ℝ) (x : M) : Prop :=
  MDifferentiableAt I 𝓘(ℝ, ℝ) f x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0

/-- The Hessian of `f : M → ℝ` at `x`, read in the preferred chart at `x`: the second derivative
at the image of `x` of the function `f ∘ (extChartAt I x).symm` on the model vector space `E`,
as a continuous bilinear form on `E`.  Derivatives are taken within the range of the model with
corners, so that the definition also makes sense at boundary points; at an interior point they
are ordinary derivatives. -/
def chartHessianB (f : M → ℝ) (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (f ∘ (extChartAt I x).symm) (Set.range I)) (Set.range I)
    (extChartAt I x x)

/-- The directions tangent to the boundary at the point `x`, read in the preferred chart at
`x`: the vectors `v` of the model vector space such that the points `p + t • v`, where `p` is the
image of `x` in the chart and `t` is small, of either sign, stay on the boundary of the range of
the model.  For the closed half-space they are, at a boundary point, the vectors of the boundary
hyperplane; at an interior point there is none. -/
def boundaryDirections (x : M) : Set E :=
  {v : E | ∀ᶠ t : ℝ in nhds 0, extChartAt I x x + t • v ∈ frontier (Set.range I)}

/-- The point `x` is a **non-degenerate critical point** of the real function `f` on the `C^2`
manifold `M` of finite dimension: `x` lies in the interior of `M`, the differential of `f`
vanishes at `x`, and the Hessian of `f` at `x` is a non-degenerate bilinear form on the tangent
space (no non-zero vector pairs to zero with every vector).  A point of the boundary is never a
non-degenerate critical point; in particular the constrained boundary points of open and closed
theories, at which only the restriction to a part of the boundary is critical, are a different
notion, not defined here.

See more: moore-segal-dbranes-ktheory-2d-tft p.68
Convention: only interior points qualify, the critical values of the source being different from the values 0 and 1 taken on the two ends; the Hessian is read in the preferred chart, and at an interior critical point of a `C^2` function every chart gives the same answer. -/
def IsNondegenerateCriticalPointB [FiniteDimensional ℝ E] [IsManifold I 2 M] (f : M → ℝ) (x : M) :
    Prop :=
  I.IsInteriorPoint x ∧ IsCriticalPoint I f x ∧
    ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0

/-- The **index** of `f : M → ℝ` at the point `x`.

* At an interior point `x`: the number of negative eigenvalues of the Hessian of `f` at `x`, that
  is, the largest dimension of a subspace of the model vector space on which the Hessian, read in
  the preferred chart at `x`, is negative definite.
* At a boundary point `x`: the index of the restriction of `f` to the boundary, that is, the
  largest dimension of such a subspace made of directions tangent to the boundary.

See more: moore-segal-dbranes-ktheory-2d-tft p.69 ; moore-segal-dbranes-ktheory-2d-tft p.73
Convention: read in the preferred chart `extChartAt I x`; 0 if the model space is infinite-dimensional or the second derivative does not exist; for `C^2` functions the chart does not matter at interior critical points nor, over `𝓡∂ n`, at critical points of the restriction to the boundary; elsewhere it may. -/
def morseIndexB (f : M → ℝ) (x : M) : ℕ :=
  sSup {n : ℕ | n ≤ Module.finrank ℝ E ∧ ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧
    (I.IsBoundaryPoint x → (V : Set E) ⊆ boundaryDirections I x) ∧
    ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0}

end Manifold
