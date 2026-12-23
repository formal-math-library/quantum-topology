/-
The mapping torus of a diffeomorphism as a manifold with its projection.
-/
import Canon.Topology.MappingTorus
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The mapping torus of a diffeomorphism, given by its projection

The mapping torus of a diffeomorphism `f` of a manifold `S` is the quotient of `S × ℝ` by the
action `n • (x, t) = (f ^ n x, t + n)` of the integers.  The action is free and properly
discontinuous, and the quotient is a manifold of one dimension more, with the smooth structure
for which the projection of `S × ℝ` is a local diffeomorphism.

Following the convention of this library for cut-and-paste constructions, no smooth structure is
put on the quotient space: this file says when a map `q : S × ℝ → M` into a manifold `M` *is*
the projection onto the mapping torus of `f`.  Orientations do not enter; when `S` is oriented
and `f` preserves the orientation, the orientation of the mapping torus is the one for which `q`
carries the product orientation of `S × ℝ` to it, the real line having its standard
orientation.

## Main definitions

* `Manifold3.IsMappingTorusQuotient I f q`: the map `q : S × ℝ → M` is the projection of `S × ℝ`
  onto the mapping torus of the diffeomorphism `f` of `S`.
* `Manifold3.realLineOrientation`: the standard orientation of the real line.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold3

variable {E₂ H₂ E H : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `q : S × ℝ → M` exhibits the manifold `M` as the **mapping torus** of the
diffeomorphism `f` of the manifold `S`, the quotient of `S × ℝ` by the action
`n • (x, t) = (f ^ n x, t + n)` of the integers: `q` is the quotient map `MappingTorusB.mk` of
this action followed by a homeomorphism from the quotient space onto `M`, and `q` is a smooth
local diffeomorphism.  In particular `q (f x, t + 1) = q (x, t)`.

See more: bonahon-liu-quantum-teichmuller-representations p.33 -/
def IsMappingTorusQuotient (I : ModelWithCorners ℝ E H) [IsManifold J ∞ S] [IsManifold I ∞ M]
    (f : S ≃ₘ^∞⟮J, J⟯ S) (q : S × ℝ → M) : Prop :=
  (∃ e : MappingTorusB f.toHomeomorph ≃ₜ M, q = e ∘ MappingTorusB.mk f.toHomeomorph) ∧
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q

/-- The **standard orientation of the real line**, as a manifold over itself: every tangent
space is `ℝ`, with the orientation of the basis that consists of the vector `1`, so that a
vector is positive when it is a positive number.

See more: standard textbooks
Convention: the positive direction is that of increasing parameter. -/
def realLineOrientation : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

end Manifold3
