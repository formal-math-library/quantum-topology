/-
Two-sided (bicollared) surfaces in manifolds with boundary.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.NhdsSet

/-!
# Two-sided surfaces

A properly embedded surface `S` in a 3-manifold `M` is *two-sided* (bicollared) when it has a
bicollar neighbourhood: a product neighbourhood `S × [-1, 1]` in `M` with `S` as its middle level
`S × {0}`, which meets the boundary of `M` exactly in `∂S × [-1, 1]`.  A sphere in 3-space and a
meridian disc of a solid torus are two-sided; a Möbius band in a solid torus is one-sided, and the
boundary of `M` itself has a collar on one side only.

As elsewhere in this folder, a surface is a subset `S : Set M` of a topological space, and the
boundary of `M` is the intrinsic boundary `TopManifold.boundary 3 M`.

## Main definitions

* `Manifold3.IsTwoSidedRel B S`: `S` has a bicollar neighbourhood in `M` that meets the subset `B`
  of `M` in the part over the points of `S` in `B`.
* `Manifold3.IsTwoSided S`: `S` is two-sided in `M`, that is, it has a bicollar neighbourhood
  compatible with the boundary of `M`.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The subset `S` of a space `M` has a bicollar neighbourhood relative to the subset `B` of `M`:
an embedding `h` of `S × [-1, 1]` in `M` whose image is a neighbourhood of `S`, which restricts to
the inclusion of `S` on the middle level `S × {0}`, and which maps the part of `S × [-1, 1]` over
the points of `S` in `B` onto the part of its image in `B`. -/
def IsTwoSidedRel (B S : Set M) : Prop :=
  ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
    (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
    range h ∈ 𝓝ˢ S ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B

/-- A subset `S` of a space `M` (a properly embedded surface in a 3-manifold) is *two-sided*, or
*bicollared*, if it has a bicollar neighbourhood: a homeomorphism `h` of `S × [-1, 1]` onto a
neighbourhood of `S` in `M` such that `h (x, 0) = x` for every point `x` of `S`, and such that
`h (∂S × [-1, 1])` is the intersection of `h (S × [-1, 1])` with the boundary of `M`.

Here `∂S × [-1, 1]` is taken to be the part of `S × [-1, 1]` over the points of `S` in the
boundary of `M`.  By invariance of domain, a point of a surface with boundary `S` that has a
bicollar neighbourhood in `M` is a boundary point of `M` exactly when it is a boundary point of
`S`, so this is the boundary of the surface.

See more: hara-kitayama-character-varieties-splittings p.10
Convention: the boundary of the surface S is read as the part of S in the boundary of M, which is the boundary of S whenever S is a surface with a bicollar neighbourhood; the empty subset counts as two-sided. -/
def IsTwoSided (S : Set M) : Prop :=
  IsTwoSidedRel (TopManifold.boundary 3 M) S

end Manifold3
