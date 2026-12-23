/-
Proof of Waldhausen's rigidity theorem.
-/
import Canon.Bridge.Proofs.Manifold3.SufficientlyLarge
import Canon.Manifold3.Haken.Statements
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken.Proofs

/-!
# Waldhausen's rigidity theorem: proof

The statement is carried to the other part of the library's notions, where it is proved.
-/

open scoped Manifold ContDiff ContinuousMap

namespace Manifold3

/-- Waldhausen's rigidity theorem.

Route: the manifolds are Haken in the other part of the library by `Manifold3.IsHaken.toOther` and have empty
boundary there; the theorem is `Canon.homeomorphic_of_homotopyEquiv_isHaken_proved`. Of what
Waldhausen's proof rests on, the loop theorem is
`Canon.IsSmoothTwoSidedSurface.exists_compressionChart_of_not_isPi1Injective`, the sphere theorem
`Canon.IsIrreducible.subsingleton_piTwo`, Nielsen's theorem on surfaces
`Canon.exists_homeomorph_inducing`, hierarchies are finite by
`Canon.Chartwise.not_forall_isStageChain_univ`, and the induction along them is
`Canon.Chartwise.isPeripherallyRigid_of_chains`; it ends with balls, where a homeomorphism of the
boundary spheres extends radially
(`Canon.Chartwise.IsCompactSide.isPeripherallyRigid_of_sphere_mem_edge`). Departures: the homotopy
equivalence is used only through the isomorphism of fundamental groups, along which an
incompressible surface is pulled back (`Canon.exists_surface_of_mulEquiv`), and no map is deformed;
an argument on coverings, `Canon.TwoSidedCut.eq_or_eq_of_relIndex_ne_zero`, replaces the theorem on
product regions. -/
theorem nonempty_homeomorph_of_homotopyEquiv_of_isHaken_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    (N : Type*) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    [CompactSpace N] [BoundarylessManifold (𝓡∂ 3) N] [ConnectedSpace N]
    (hM : IsHaken M) (hN : IsHaken N) (h : Nonempty (M ≃ₕ N)) :
    Nonempty (M ≃ₜ N) :=
  Canon.homeomorphic_of_homotopyEquiv_isHaken_proved hM.toOther hN.toOther
    (TopManifold.other_manifoldBoundary_eq_empty_iff.2 inferInstance)
    (TopManifold.other_manifoldBoundary_eq_empty_iff.2 inferInstance) h

end Manifold3
