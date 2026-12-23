/-
Orientations of the boundary that are positive or negative on a part of the boundary.
-/
import Canon.Manifold.OrientedBoundary

/-!
# Positive and negative orientations on a boundary edge

The boundary of an oriented manifold `W` has its boundary orientation, but it can be given any
other orientation as well. On a connected piece of the boundary, such as a boundary edge of a
punctured bordered surface, an orientation of the boundary either is the boundary orientation
or is its reverse: it is positive or negative on that piece. As the boundary is a set in
Mathlib, an orientation of it is an orientation of a manifold `M` together with a map
`j : M → W` that identifies `M` with the boundary.

## Main definition

* `Manifold.Orientation.HasSignOn o j oW b ε`: the orientation `o` of `M` is positive
  (`ε = 1`) or negative (`ε = -1`) on the set `b` of points of `W`.
-/

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The orientation `o` **has sign `ε` on** the set `b`. Here `o` is an orientation of a
manifold `M` which the map `j` identifies with the boundary of the oriented manifold `(W, oW)`,
and `b` is a set of points of `W`.

* For `ε = 1` the orientation `o` is **positive on** `b`: at every point of `M` that `j` sends
  into `b` it is the orientation which the boundary gets from `oW`.
* For `ε = -1` the orientation `o` is **negative on** `b`: at every such point it is the
  reverse of the orientation which the boundary gets from `oW`.

The orientation which the boundary gets from `oW` is the boundary orientation of
`Manifold.Orientation.IsBoundary`, outward normal first. When `W` is a punctured bordered
surface, the pair `(M, j)` with `o` is its boundary with an orientation of it, and `b` is a
boundary edge, a connected component of the boundary.

See more: le-triangular p.12
See more: le-triangular p.5
See more: le-triangular p.6
See more: le-triangular p.12
Convention: the punctured bordered surface is the manifold `W` itself; an orientation of its boundary is an orientation of a manifold `M` with a map `j` onto the boundary, which is a set in Mathlib; any dimension and any set `b` are allowed; positive is `ε = 1`, negative is `ε = -1`. -/
def Orientation.HasSignOn (o : Orientation I M) (j : M → W) (oW : Orientation J W) (b : Set W)
    (ε : ℤˣ) : Prop :=
  ∃ o' : Orientation I M, o'.IsBoundary j oW ∧
    ∀ x, j x ∈ b → o.toFun x = if ε = 1 then o'.toFun x else (-o').toFun x

end Manifold
