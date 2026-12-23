import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Oriented regluing along a splitting surface

An oriented 3-manifold is split by a closed two-sided surface into two pieces, cut there and
glued again by a homeomorphism of the surface; the result is oriented so that each piece keeps
its orientation.

## Main definitions

* `Manifold3.IsTwoSidedSplitting H₁ H₂`: the pieces `H₁`, `H₂` are the two sides of a closed
  bicollared surface.
* `Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN`: `oN` orients a manifold obtained by regluing `H₁`
  and `H₂` by `ψ`, extending the orientations of the two pieces.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The closed pieces `H₁` and `H₂` cover the space, their intersection `E` is compact and has a
bicollar, an open embedding of `E × ℝ` with `E` as zero level which has the negative levels in
`H₁` and the positive levels in `H₂`.  So `E` is a closed two-sided surface, and each piece is
bounded by it. -/
def IsTwoSidedSplitting {X : Type*} [TopologicalSpace X] (H₁ H₂ : Set X) : Prop :=
  IsClosed H₁ ∧ IsClosed H₂ ∧ H₁ ∪ H₂ = univ ∧ IsCompact (H₁ ∩ H₂) ∧
    ∃ c : ↥(H₁ ∩ H₂) × ℝ → X, IsOpenEmbedding c ∧ ∀ x : ↥(H₁ ∩ H₂), c (x, 0) = x ∧
      ∀ t, (c (x, t) ∈ H₁ ↔ t ≤ 0) ∧ (c (x, t) ∈ H₂ ↔ 0 ≤ t)

/-- The oriented manifold `(N, oN)` is obtained from `(M, oM)` by **cutting along `H₁ ∩ H₂` and
regluing by `ψ`**, each piece keeping the orientation it has in `M`.  The two pieces split `M`
along a closed two-sided surface and `ψ` is a homeomorphism of that surface; the pieces embed in
`N` as closed subsets which cover it and meet exactly in the image of the surface, where `x` in
the first piece is `ψ x` in the second; both embeddings are smooth and orientation preserving on
the interiors.  So a gluing map which reverses the orientation of the surface as the boundary of
the first piece gives no oriented regluing.  In dimension 3 topological surfaces and their
homeomorphisms are the same as smooth ones up to isotopy, so nothing is lost by gluing along them.
A smooth surgery along a separating closed surface is an instance, with the same direction of
gluing (`isOrientedRegluing_of_smooth_surgery` in the tests), and for a smooth surface and a
diffeomorphism of it there are no others (`FurtherTheory.isOrientedRegluing_iff_isCutSurgery`).
So is a smooth surgery along a surface `E` that has boundary or does not separate `M`: the second
piece is then a collar of `E` on one side (`exists_isOrientedRegluing_of_smooth_surgery`).

See more: mss-torelli-group-johnson p.14
See more: standard textbooks
Convention: x of piece 1 is glued to ψ x; the closed surface separates M; for E with boundary or not separating, piece 2 is a collar of E; only a bicollar is asked; surface and ψ are topological; N's smooth structure extends the open pieces', free on the seam (same in dimension 3); pieces and ψ keep orientation -/
def IsOrientedRegluing (oM : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) (oN : Manifold.Orientation (𝓡 3) N) : Prop :=
  IsTwoSidedSplitting H₁ H₂ ∧ IsHomeomorph ψ ∧
    ∃ (j₁ j₂ : M → N), IsClosedEmbedding (H₁.domRestrict j₁) ∧
      IsClosedEmbedding (H₂.domRestrict j₂) ∧
      j₁ '' H₁ ∪ j₂ '' H₂ = univ ∧ j₁ '' H₁ ∩ j₂ '' H₂ = j₁ '' (H₁ ∩ H₂) ∧
      (∀ x : ↥(H₁ ∩ H₂), j₁ x = j₂ (ψ x)) ∧
      (∀ x ∈ interior H₂, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j₂ x ∧ oM.PreservesAt oN j₂ x) ∧
      ∀ x ∈ interior H₁, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j₁ x ∧ oM.PreservesAt oN j₁ x

end Manifold3
