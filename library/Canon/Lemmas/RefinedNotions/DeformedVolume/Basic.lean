/-
Developing maps of a cone metric along a hyperbolic knot.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Lemmas.Hyperbolic.InfinityStabiliser

/-!
# Developing maps of a cone metric

Let the complement of a subset `K` carry a complete hyperbolic structure, so that hyperbolic space
is its universal cover.  A complete cone metric with singular locus `K` has a developing map there,
with a holonomy, and the holonomy has equivariant maps of the points at infinity.

## Main definitions

* `RefinedNotions.IsConeDevelopment`: a cone metric with these two maps.
* `RefinedNotions.IsMeridian`: the covering transformation of a small loop about `K`.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Topology
open scoped MatrixGroups OnePoint

namespace RefinedNotions

variable {N : Type*} [t : TopologicalSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}

/-- The metric `m` makes `N` a complete cone manifold with singular locus `K` and cone angle `θ`,
`dev` is a developing map of `m` on the universal cover of the complement of `K`, and `φ` is a map
of the points at infinity with the same holonomy as `dev`. -/
structure IsConeDevelopment (hΓ : S.IsOriented) (θ : ℝ) (m : MetricSpace N)
    (dev : UpperHalfSpace → UpperHalfSpace) (φ : OnePoint ℂ → OnePoint ℂ) : Prop where
  /-- The metric gives the topology. -/
  topology_eq : m.toUniformSpace.toTopologicalSpace = t
  /-- The metric is complete. -/
  completeSpace : @CompleteSpace N m.toUniformSpace
  /-- The metric is a cone metric. -/
  isConeManifold : @IsConeManifold N m K fun _ => θ
  /-- The developing map is a local isometry. -/
  exists_dist_eq (p : UpperHalfSpace) : ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
    dist (dev q) (dev q') = m.dist (S.proj q) (S.proj q')
  /-- The two maps have one holonomy. -/
  exists_holonomy : letI := infinityAction hΓ
    ∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
      ∀ w : OnePoint ℂ, φ (γ • w) = moebiusAtInfinity A (φ w)

variable (S) in
/-- The covering transformation `γ` is a meridian of `K`: about a point of `K` there are coordinates
in `ℂ × ℝ` in which `K` is the axis `0 × ℝ`, off the axis they are `(exp w, s)`, and `γ` takes `w`
to `w + 2πi`. -/
def IsMeridian (γ : S.Γ) : Prop :=
  ∃ (c : OpenPartialHomeomorph N (ℂ × ℝ)) (f : ℂ × ℝ → UpperHalfSpace),
    c.target = Set.univ ∧ (∀ x ∈ c.source, x ∈ K ↔ (c x).1 = 0) ∧ Continuous f ∧
    (∀ w s, (S.proj (f (w, s)) : N) = c.symm (Complex.exp w, s)) ∧
    ∀ w s, f (w + 2 * Real.pi * Complex.I, s) = γ.1 (f (w, s))

end RefinedNotions
