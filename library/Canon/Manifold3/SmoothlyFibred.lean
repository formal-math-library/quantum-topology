/-
Classes of 3-manifolds induced by smooth fibre bundles over the circle.
-/
import Canon.Manifold3.SmoothSurfaceBundle
import Canon.Topology.FibersOverCircle
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smoothly fibred classes

An integral class `φ : π₁(N, x₀) → ℤ` of a smooth 3-manifold with boundary is fibred, in the
sense of Thurston's theorems on the norm ball, when a smooth surface bundle `p : N → S¹` has
`p_* = φ` on fundamental groups, that is, when it is the pullback of a generator of `H¹(S¹; ℤ)`
under such a bundle.

## Main definition

* `Manifold3.IsSmoothlyFibred φ`: a smooth fibre bundle over the circle induces `φ`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The class `φ` is **smoothly fibred**: some map `f : N → S¹` is a smooth surface bundle, that
is, a map smoothly locally trivial in both directions with smooth surfaces, possibly with
boundary, as fibres, and induces `φ` on fundamental groups.

See more: afw-3-manifold-groups p.67
Convention: item (E.5) for an integral class, a homomorphism `π₁(N) → ℤ`, `π₁(S¹) = ℤ` by the counterclockwise generator (the inverse class is fibred with it); fibres may be disconnected; outside the source's domain the same condition is the default, so compactness and orientability of `N` are not asked. -/
def IsSmoothlyFibred {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : Prop :=
  ∃ f : C(N, Circle), IsSmoothSurfaceBundle f ∧
    ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ

end Manifold3
