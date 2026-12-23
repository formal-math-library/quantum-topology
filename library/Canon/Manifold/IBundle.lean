/-
Smooth `I`-bundles together with a zero section.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Smooth `I`-bundles with a zero section

In skein theory a surface `F` is thickened to a three-manifold `M`: the product `F × [0, 1]`
or, when `F` is not orientable, the twisted `I`-bundle over `F` whose total space is
orientable.  Curves and diagrams drawn on `F` are then read inside `M` by placing `F` at the
middle level `F × {1/2}`, the zero section of the bundle.

This file states that situation for a pair of maps between smooth manifolds: a projection
`p : M → F` and a section `s : F → M`.  The manifolds are modelled on arbitrary models with
corners, so that `F` may have boundary and `M` the corners along `∂F × {0, 1}`.

## Main definition

* `Manifold.IsIBundleWithZeroSection I J p s`: the map `p` is a smooth locally trivial bundle
  with fibre `[0, 1]`, and in the local trivialisations `s` is the level `1/2`.
-/

open Bundle
open scoped Manifold ContDiff

namespace Manifold

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- The pair `(p, s)` is a **smooth `I`-bundle with zero section**: `p : M → F` is a smooth
locally trivial fibre bundle whose fibre is the closed unit interval, and `s : F → M` is its
middle level.  Precisely, every point `b` of the base `F` lies in the base set `U` of a local
trivialisation `e` of `p` (a homeomorphism of `p ⁻¹' U` onto `U × [0, 1]` commuting with the
projections to `U`) such that `e` and its inverse are smooth, of class `C^∞` for the model
`I` on `M` and the product of the model `J` of `F` with the half-line model of the interval,
and such that for all `y` in `U` the point `s y` lies over `y` at height `1/2`.

The product `F × [0, 1]` with the section `y ↦ (y, 1/2)` is the basic example.  Twisted bundles
are allowed: nothing is asked of the transition maps beyond smoothness and fixing the level
`1/2`.  No orientation is part of the notion.

See more: standard textbooks
Convention: the zero section is normalised to the level `1/2` of the fibre, the closed interval from `0` to `1`, in the local trivialisations; every other level strictly between `0` and `1` gives the same notion. -/
def IsIBundleWithZeroSection (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] (p : M → F) (s : F → M) : Prop :=
  ∀ b : F, ∃ e : Trivialization unitInterval p, b ∈ e.baseSet ∧
    ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source ∧
    ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target ∧
    ∀ y ∈ e.baseSet, p (s y) = y ∧ ((e (s y)).2 : ℝ) = 1 / 2

end Manifold
