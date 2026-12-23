/-
Compact sides of functions on 3-manifolds, and their rigidity relative to the boundary.
-/
import Canon.Export.Waldhausen.PathClassMatching
import Canon.Manifold3.Irreducible
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Peripheral rigidity

A compact side is a compact piece `{0 ≤ h}` of a 3-manifold without boundary that a regular zero
level of a smooth function cuts out; its edge is the zero set. A side is peripherally rigid with
respect to a manifold `M` when it is determined, among the irreducible proper compact sides of `M`,
by its edge together with the classes of paths between points of the edge. This is the conclusion
of Waldhausen's theorem that an isomorphism of fundamental groups respecting the peripheral
structure is induced by a homeomorphism, in a form without base points.

## Main definitions

* `Manifold3.IsCompactSide h`: `{0 ≤ h}` is a compact side.
* `Manifold3.IsPeripherallyRigid M h`: the side `{0 ≤ h}` is peripherally rigid with respect to
  `M`.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type*} [TopologicalSpace N]

/-- The function `h` on a 3-manifold without boundary cuts out a *compact side* `{0 ≤ h}`: it is
smooth, zero is a regular value of it, and `{0 ≤ h}` is compact. When the atlas of `N` is smooth
the side is then a compact 3-manifold whose boundary, the edge of the side, is `{h = 0}`.

See more: standard textbooks
Convention: sides are the nonnegative ones; the empty side, and the whole of a compact manifold, are compact sides. -/
structure IsCompactSide [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (h : N → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  /-- No zero is a critical point. -/
  mfderiv_ne_zero : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  /-- The side is compact. -/
  isCompact : IsCompact {x | 0 ≤ h x}

/-- The side `{0 ≤ h}` of `h` is *peripherally rigid* with respect to the 3-manifold `M`: for
every compact side `{0 ≤ k}` of `M` that is not all of `M` and in whose interior `{0 < k}` every
embedded 2-sphere bounds a ball, each matching of path classes along a homeomorphism of the edges
`{k = 0}` and `{h = 0}` is realised by a homeomorphism of the two sides.

A matching of path classes is an isomorphism of fundamental groupoids on the points of the edges,
so the base-point free form of an isomorphism of fundamental groups that respects the peripheral
structure; realising it means extending the homeomorphism of the edges and inducing it.

See more: standard textbooks
Convention: only sides of `M` other than `M` itself are compared, since such a side of a connected `M` has boundary on each component; `h` may be any function on any space, of which only the pair of `{0 ≤ h}` and `{h = 0}` matters. -/
def IsPeripherallyRigid (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : N → ℝ) : Prop :=
  ∀ k : M → ℝ, IsCompactSide k → IsIrreducible {x | 0 < k x} → {x | 0 ≤ k x} ≠ Set.univ →
    ∀ (b : {p : {x // 0 ≤ k x} | k p = 0} ≃ₜ {p : {x // 0 ≤ h x} | h p = 0})
      (Θ : Export.PathClassMatching b),
      ∃ H : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ h x}, Θ.IsRealisedBy H

end Manifold3
