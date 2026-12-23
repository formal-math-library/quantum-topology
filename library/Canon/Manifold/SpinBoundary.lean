/-
Spin structures on a manifold with boundary and the spin structures they induce on the boundary.
-/
import Canon.Manifold.SpinStructure
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Spin boundaries

Let `W` be a connected oriented manifold with boundary and `M` a connected oriented manifold of
one dimension less, identified with the boundary of `W` by an embedding `j`.  A positively
oriented frame `(e_1, …, e_n)` of `M` at `x` together with an outward pointing vector `ν` of `W`
at `j x` gives the frame `(ν, dj e_1, …, dj e_n)` of `W` at `j x`, and with the convention that
the outward normal comes first this frame is positively oriented.  Along a map of this form from
the oriented frame bundle of `M` to that of `W`, a spin structure of `W` pulls back to a spin
structure of `M`: the spin structure induced on the boundary.

## Main definitions

* `Manifold.IsOutwardPointing J p v`: the tangent vector `v` at the boundary point `p` points
  out of the manifold.
* `Manifold.SpinStructureB.IsBoundaryOf σ j F τ`: the manifold `M` with spin structure `σ` is the
  boundary, by `j`, of the manifold `W` with spin structure `τ`, with `F` a map of frame bundles
  that puts an outward vector in front of the frames of `M`.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The tangent vector `v` at the point `p` of the manifold `W` points outward: `p` is a
boundary point and, in the preferred chart at `p`, the points `φ(p) - t v` lie in the interior
of the model domain for all small `t > 0`.  For a half-space model `{x | 0 ≤ x 0}` this says
that the coordinate `v 0` is negative. -/
def IsOutwardPointing (J : ModelWithCorners ℝ E' H') {W : Type*} [TopologicalSpace W]
    [ChartedSpace H' W] (p : W) (v : TangentSpace J p) : Prop :=
  J.IsBoundaryPoint p ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      extChartAt J p p - t • @id E' v ∈ interior (Set.range J)

/-- The connected manifold `M` with orientation `oM` and spin structure `σ` is the **spin
boundary** of the connected manifold `W` with orientation `oW` and spin structure `τ`, by the map
`j : M → W` and the map `F` of oriented frame bundles:

* `j` is continuously differentiable and a topological embedding onto the boundary of `W`, and
  the dimension of `W` is one more than that of `M`;
* `F` sends a positively oriented frame `(e_1, …, e_n)` of `M` at `x` to a positively oriented
  frame of `W` at `j x` of the form `(ν, dj e_1, …, dj e_n)` with `ν` an outward pointing vector;
* a point `x` of `M` carries a positively oriented frame if some positively oriented frame of
  `W` at `j x` begins with an outward pointing vector;
* `σ` is the pull-back of `τ` along `F`: `σ g = τ (F_* g)` for `g` in the fundamental group of
  the frame bundle of `M`.

The second condition makes `oM` the boundary orientation of `oW`; the third matters in
dimension zero only.  The map `F` is a harmless choice: with another such map the relation
holds as well, once `τ` is moved along a path between the two base frames.

See more: ohtsuki-problems-invariants p.142
See more: beke-hayden-tour-dimension-four p.15
Convention: outward normal first: `(e_i)` is positive iff `(ν, e_i)` is; the case of connected `M` and `W` (connected boundary); any two maps `F` of this form are homotopic, so the choice is harmless; dimensions are `finrank`, 0 in infinite dimension, where no `p₀` exists and the relation is empty. -/
def SpinStructureB.IsBoundaryOf [ConnectedSpace M] [ConnectedSpace W] {oM : Orientation I M}
    {oW : Orientation J W}
    {p₀ : OrientedFrameBundle oM} (σ : SpinStructureB oM p₀) (j : M → W)
    (F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)) (τ : SpinStructureB oW (F p₀)) :
    Prop :=
  ContMDiff I J 1 j ∧ Topology.IsEmbedding j ∧ Set.range j = J.boundary W ∧
    (∃ h : finrank ℝ E + 1 = finrank ℝ E',
      (∀ p : OrientedFrameBundle oM,
        (F p).1.1 = j p.1.1 ∧
          IsOutwardPointing J (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast h 0)) ∧
          ∀ i : Fin (finrank ℝ E), (F p).1.2 (Fin.cast h i.succ) =
            ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩) ∧
      ∀ (x : M) (q : OrientedFrameBundle oW), q.1.1 = j x →
        IsOutwardPointing J q.1.1 (OrientedFrameBundle.vec q (Fin.cast h 0)) →
        ∃ p : OrientedFrameBundle oM, p.1.1 = x) ∧
    ∀ g : FundamentalGroup (OrientedFrameBundle oM) p₀,
      σ.1 g = τ.1 (FundamentalGroup.map F p₀ g)

end Manifold
