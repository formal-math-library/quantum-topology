/-
The tangent bundle of a manifold with boundary and its structure along the boundary.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Data.Sign.Defs

/-!
# The tangent bundle of a manifold with boundary

The tangent bundle of a smooth manifold with boundary `X` is built as for a manifold without
boundary; in Mathlib it is `TangentBundle I X`, whose points are the pairs `(x, v)` of a point
`x` of `X` and a vector `v` of the tangent space `TangentSpace I x`, with the projection
`(x, v) ↦ x`.  Over the boundary it has more structure.  At a boundary point `x` the vectors
tangent to the boundary form a hyperplane of the tangent space, and the vectors off this
hyperplane are of two kinds, those pointing into `X` and those pointing out of `X`, told apart
by smooth paths that start, or end, at `x`.  So the part of the bundle over the boundary is cut
into three pieces.

## Main definitions

* `Manifold.tangentBundleWithBoundary I M`: the tangent bundle of the smooth manifold `M` with
  its structure along the boundary: the projection of the bundle together with the three
  pieces of its part over the boundary.

It is built from `Manifold.boundaryTangentSpace I x`, the tangent space of the boundary at `x`,
from the predicates `Manifold.PointsInto I x v` and `Manifold.PointsOutOf I x v`, and from
`Manifold.tangentBundleBoundaryPiece I M s`, the piece with sign `s`: the vectors tangent to the
boundary for `s = 0`, those pointing into `M` for `s = 1`, and those pointing out of `M` for
`s = -1`.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent space of the boundary at the point `x` of the manifold `M`, as a subspace of the
tangent space of `M` at `x`: the linear span of the velocities at time `0` of the smooth paths
`p : (-ε, ε) → M`, `ε > 0`, that pass through `x` at time `0` and stay in the boundary of `M`.
At an interior point of `M` no path qualifies, and the subspace is zero. -/
noncomputable def boundaryTangentSpace (x : M) : Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ {v | ∃ ε > (0 : ℝ), ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ p (Ioo (-ε) ε) ∧
    (∀ t ∈ Ioo (-ε) ε, p t ∈ I.boundary M) ∧ p 0 = x ∧ mfderiv 𝓘(ℝ) I p 0 (1 : ℝ) = v}

/-- The tangent vector `v` at the point `x` points into the manifold `M`: the point `x` lies on
the boundary of `M`, the vector `v` is not tangent to the boundary, and there are a number
`ε > 0` and a smooth path `p : [0, ε) → M` with `p 0 = x` whose velocity at time `0` is `v`. -/
def PointsInto (x : M) (v : TangentSpace I x) : Prop :=
  x ∈ I.boundary M ∧ v ∉ boundaryTangentSpace I x ∧
    ∃ ε > (0 : ℝ), ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ p (Ico 0 ε) ∧ p 0 = x ∧
      mfderivWithin 𝓘(ℝ) I p (Ico 0 ε) 0 (1 : ℝ) = v

/-- The tangent vector `v` at the point `x` points out of the manifold `M`: the point `x` lies
on the boundary of `M`, the vector `v` is not tangent to the boundary, and there are a number
`ε > 0` and a smooth path `p : (-ε, 0] → M` with `p 0 = x` whose velocity at time `0` is `v`. -/
def PointsOutOf (x : M) (v : TangentSpace I x) : Prop :=
  x ∈ I.boundary M ∧ v ∉ boundaryTangentSpace I x ∧
    ∃ ε > (0 : ℝ), ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ p (Ioc (-ε) 0) ∧ p 0 = x ∧
      mfderivWithin 𝓘(ℝ) I p (Ioc (-ε) 0) 0 (1 : ℝ) = v

variable (M)

/-- The three pieces of the part of the tangent bundle of `M` over the boundary of `M`, one for
each sign `s`:

* for `s = 0`, the pairs `(x, v)` with `x` on the boundary and `v` tangent to the boundary, that
  is, in the subspace `Manifold.boundaryTangentSpace I x`, which for a manifold with boundary is
  a hyperplane of the tangent space;
* for `s = 1`, the pairs `(x, v)` with `x` on the boundary and `v` pointing into `M`: the vector
  `v` is not tangent to the boundary and is the velocity at time `0` of a smooth path
  `p : [0, ε) → M`, `ε > 0`, with `p 0 = x`;
* for `s = -1`, the pairs `(x, v)` with `x` on the boundary and `v` pointing out of `M`: the
  vector `v` is not tangent to the boundary and is the velocity at time `0` of a smooth path
  `p : (-ε, 0] → M`, `ε > 0`, with `p 0 = x`. -/
def tangentBundleBoundaryPiece : SignType → Set (TangentBundle I M)
  | .zero => {p | p.1 ∈ I.boundary M ∧ p.2 ∈ boundaryTangentSpace I p.1}
  | .pos => {p | PointsInto I p.1 p.2}
  | .neg => {p | PointsOutOf I p.1 p.2}

/-- **The tangent bundle of a smooth manifold with boundary, with its structure along the
boundary.**  Let `M` be a smooth manifold with boundary.  Its tangent bundle is built as for a
manifold without boundary: it is the smooth vector bundle `TangentBundle I M` over `M`, whose
total space is the set of pairs `(x, v)` of a point `x` of `M` and a vector `v` of the tangent
space of `M` at `x`, and whose fibre over `x` is that tangent space.  This is the bundle
together with its additional structure at the boundary, given as a pair:

* the projection `(x, v) ↦ x` of the total space of the tangent bundle onto `M`;
* the three pieces into which the part of the bundle over the boundary of `M` is cut, one for
  each sign `s`: the pairs `(x, v)` with `x` on the boundary and `v` tangent to the boundary for
  `s = 0`, with `v` pointing into `M` for `s = 1`, and with `v` pointing out of `M` for
  `s = -1`.  A vector at a boundary point `x` points into `M` when it is not tangent to the
  boundary and is the velocity at time `0` of a smooth path `p : [0, ε) → M`, `ε > 0`, with
  `p 0 = x`; it points out of `M` when it is not tangent to the boundary and is the velocity at
  time `0` of a smooth path `p : (-ε, 0] → M`, `ε > 0`, with `p 0 = x`.

See more: standard textbooks
Convention: the bundle is Mathlib's `TangentBundle I M`; `M` is smooth over any model with corners `I`, the half-space models giving the manifolds with boundary; the pieces are indexed by the signs `0`, `1`, `-1`; a path is a map `ℝ → M` smooth on its interval, its velocity the one-sided derivative at `0`. -/
def tangentBundleWithBoundary [IsManifold I ∞ M] :
    (TangentBundle I M → M) × (SignType → Set (TangentBundle I M)) :=
  (Bundle.TotalSpace.proj, tangentBundleBoundaryPiece I M)

end Manifold
