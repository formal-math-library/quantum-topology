/-
Incompressible surfaces: the loop condition against injectivity on fundamental groups.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.TwoSided
import Canon.Surface.Curve
import Canon.Surface.ProjectivePlane
import Canon.TopManifold.Submanifold
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Incompressible surfaces: loops and fundamental groups

For a two-sided surface `S` properly embedded in a 3-manifold `M`, the loop form of
incompressibility is equivalent to injectivity of `π₁(S, x) → π₁(M, x)` at every base point; this
rests on the loop theorem.

A 3-manifold is a Hausdorff space with Mathlib's charted-space structure over the closed
half-space `EuclideanHalfSpace 3`, and its boundary is the set `TopManifold.boundary 3 M` of its
boundary points.  The surface is a subset `S` of `M`.  The closed disc is the closed unit ball
of `ℂ`, the 2-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 3)`, and a projective plane is
a space with `Surface.IsProjectivePlane`, a quotient of that sphere by the antipodal map.  The
components of `S` are its connected components `connectedComponentIn S x`.
-/

open Set Topology

namespace Manifold3

/-- **Loop condition and `π₁`-injectivity for two-sided surfaces** (after Thurston; the
implication from loops to groups is the loop theorem of Papakyriakopoulos).

Let `M` be a Hausdorff 3-manifold with possibly empty boundary and `S` a surface properly
embedded in `M` (`hS`) that is two-sided in `M`, that is, has a bicollar neighbourhood (`hS2`).
Suppose that no component of `S` is a 2-sphere (`hsph`), a projective plane (`hproj`), or a
disc parallel into the boundary of `M` (`hdisc`).  Then the following are equivalent.

* Every simple closed curve `γ` on `S` that is the boundary circle of an embedded closed disc of
  `M` meeting `S` in `γ` only is also the boundary circle of an embedded closed disc of `S`.
* For every point `x` of `S`, the inclusion of `S` in `M` induces an injective homomorphism from
  the fundamental group of `S` at `x` to that of `M` at `x`.

Catalogue: qt-prop-equivalence-of-loop-incompressibility-and-pi-1-injectivity-v
First proved or stated (we believe): Papakyriakopoulos (1957), On solid tori; Papakyriakopoulos (1957), On Dehn's lemma and the asphericity of knots; Stallings (1960), On the loop theorem. -/
theorem loop_condition_iff_pi1_injective {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (S : Set M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (hS2 : IsTwoSided S)
    (hsph : ∀ x ∈ S, ¬ Nonempty
      (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hproj : ∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x))
    (hdisc : ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) →
      ¬ IsBoundaryParallel (connectedComponentIn S x)) :
    (∀ γ : Set S, Surface.IsSimpleClosedCurve γ →
        (∃ d : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧
          d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Subtype.val '' γ ∧
          range d ∩ S = Subtype.val '' γ) →
        Surface.BoundsDisk γ) ↔
      ∀ x : S, Function.Injective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x) := sorry

end Manifold3
