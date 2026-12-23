/-
Proof of the equivalence of the loop condition and injectivity on fundamental groups.
-/
import Canon.Manifold3.Incompressible.Statements
import Canon.Bridge.Proofs.Surface.Piece

/-!
# Proof of the loop condition criterion for two-sided surfaces
-/

open Set Topology

attribute [local instance 2000] NormedField.toNormedCommRing

namespace Manifold3

/-- **Loop condition and `π₁`-injectivity for two-sided surfaces**, proved.

Route: the source rests the passage from loops to groups on the loop theorem, used here as
`IsProperlyEmbeddedSurface.exists_isCompressingDisc_of_not_isPi1Injective` through
`loopCondition_iff_injective`; the converse spans a null-homotopic simple closed curve by a disc
(`boundsDisk_range_of_nullhomotopic`). Departures: the manifold need not be second countable, so
the argument runs on an open piece chosen by `IsTwoSided.exists_piece`; the hypotheses on sphere,
projective plane and boundary-parallel disc components are not needed for the equivalence. -/
theorem loop_condition_iff_pi1_injective_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (S : Set M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (hS2 : IsTwoSided S)
    (_hsph : ∀ x ∈ S, ¬ Nonempty
      (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (_hproj : ∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x))
    (_hdisc : ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) →
      ¬ IsBoundaryParallel (connectedComponentIn S x)) :
    (∀ γ : Set S, Surface.IsSimpleClosedCurve γ →
        (∃ d : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧
          d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Subtype.val '' γ ∧
          range d ∩ S = Subtype.val '' γ) →
        Surface.BoundsDisk γ) ↔
      ∀ x : S, Function.Injective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x) :=
  loopCondition_iff_injective hS hS2

end Manifold3
