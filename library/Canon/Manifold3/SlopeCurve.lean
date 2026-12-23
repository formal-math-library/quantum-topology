/-
Simple closed curves in a given class of the fundamental group.
-/
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Topology.Maps.Basic

/-!
# Curves of a given slope

On a torus `T` a slope is recorded by a primitive element `α` of the fundamental group, up to
inversion.  An essential simple closed curve of `T`, that is a subset that is the image of an
embedding of the circle and is not null-homotopic, is a curve of that slope when, for one of its
two directions, it runs around the free homotopy class of `α`.

The definition is stated for a subset of an arbitrary space and a non-trivial element of its
fundamental group.  For a surface `S` in a 3-manifold `N` with boundary torus `T`, the boundary
components of `S` are the connected components of `S ∩ T`, read as subsets of `T`.

## Main definition

* `Manifold3.IsCurveOfSlope α c`: the subset `c` is an essential simple closed curve
  representing `α`.
-/

namespace Manifold3

variable {T : Type*} [TopologicalSpace T]

/-- The subset `c` of the space `T` is a *curve of slope* `α`, for an element `α` of the
fundamental group `π₁(T, b)`: the element `α` is not trivial, and there is a topological
embedding `γ` of the circle into `T` with image `c` such that `α` represents the free loop `γ`,
that is, `α` is the class of the loop that runs from `b` along some path to the curve, once
around the curve, and back.  Since `α ≠ 1`, the curve is essential: it is not null-homotopic.

Reversing the direction of `γ` shows that a curve of slope `α` is also a curve of slope `α⁻¹`,
and the condition depends only on the conjugacy class of `α`.

See more: standard textbooks
Convention: a slope is recorded by a non-trivial element of the fundamental group, determined up to inversion and conjugation, instead of the unoriented isotopy class of the curve; the curve is essential because that element is not 1, and it may be run in either direction. -/
def IsCurveOfSlope {b : T} (α : FundamentalGroup T b) (c : Set T) : Prop :=
  α ≠ 1 ∧ ∃ γ : C(Circle, T), Topology.IsEmbedding γ ∧ Set.range γ = c ∧
    FundamentalGroup.RepresentsLoop α γ

end Manifold3
