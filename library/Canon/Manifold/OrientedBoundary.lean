/-
The oriented boundary of an oriented manifold with boundary.
-/
import Canon.Manifold.Orientation
import Canon.Manifold.SpinBoundary
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Oriented boundaries

The boundary of an oriented manifold `W` with boundary is oriented by the rule "outward normal
first": tangent vectors `e_1, …, e_n` of the boundary at a point form a positively oriented
basis exactly when `ν, e_1, …, e_n` is a positively oriented basis of the tangent space of `W`
there, for an outward pointing vector `ν`.  The boundary is not a manifold of its own in
Mathlib, so an oriented manifold `M` of one dimension less is compared with it through a map
`j : M → W`.

## Main definition

* `Manifold.Orientation.IsBoundary oM j oW`: the manifold `M` with the orientation `oM` is, by
  the map `j`, the boundary of the manifold `W` with the orientation `oW`, with its boundary
  orientation.
-/

open scoped Manifold
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The manifold `M` with the orientation `oM` is the **oriented boundary** of the manifold `W`
with the orientation `oW`, by the map `j : M → W`:

* `j` is continuously differentiable, a topological embedding onto the boundary of `W`, with
  injective differentials, and the dimension of `W` is one more than that of `M`;
* `oM` is the boundary orientation of `oW`, outward normal first: whenever `e_1, …, e_n` is a
  basis of the tangent space of `M` at `x` and `ν, dj e_1, …, dj e_n` is a basis of the tangent
  space of `W` at `j x` whose first vector `ν` points outward (`Manifold.IsOutwardPointing`),
  the basis `e_1, …, e_n` is positive for `oM` exactly when `ν, dj e_1, …, dj e_n` is positive
  for `oW`.

For a manifold `M` of dimension zero the basis of the tangent space is empty and the condition
gives every point of `M` a sign: the sign is `+` exactly when the outward vectors at its image
are positive for `oW`.

See more: bcgp-non-semisimple-tqft p.10
See more: standard textbooks
Convention: outward normal first; the boundary is the image of a manifold M under a map j, as Mathlib's boundary is a set; orientations are `Manifold.Orientation`; dimensions are `finrank`, so no relation holds unless the model space of W has dimension one more than that of M. -/
def Orientation.IsBoundary (oM : Orientation I M) (j : M → W) (oW : Orientation J W) : Prop :=
  ContMDiff I J 1 j ∧ Topology.IsEmbedding j ∧ Set.range j = J.boundary W ∧
    (∀ x, Function.Injective (mfderiv I J j x)) ∧
    ∃ h : finrank ℝ E + 1 = finrank ℝ E',
      ∀ (x : M) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
        (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x))),
        IsOutwardPointing J (j x) (c (Fin.cast h 0)) →
          (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I J j x (b i)) →
            (b.orientation = oM.toFun x ↔ c.orientation = oW.toFun (j x))

end Manifold
