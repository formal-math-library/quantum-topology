import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.CutPaste
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.HalfSpaceModel
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ModelTransport
import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# Isomorphisms of fundamental groups of closed Haken manifolds

An isomorphism of the fundamental groups of closed Haken manifolds passes to smooth models, the
second with a smooth π₁-injective surface that is no sphere. When it gives a dual surface along
which the paths of the two cut manifolds correspond, and cut sides are peripherally rigid, it is
induced by a homeomorphism.

## Main results

* `Canon.exists_homeomorph_inducing_of_cuts`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The fundamental groups of the components of a connected π₁-injective two-sided closed surface
that is no sphere are infinite. -/
theorem IsSmoothTwoSidedSurface.infinite_fundamentalGroup_component {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (hor : IsOrientableManifold 3 M) (hbd : manifoldBoundary 3 M = ∅) {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hconn : IsConnected S)
    (hsph : IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ x ∈ S, ∀ y : connectedComponentIn S x,
      Infinite (FundamentalGroup (connectedComponentIn S x) y) := fun x hx => by
  rw [show connectedComponentIn S x = S from subset_antisymm (connectedComponentIn_subset _ _)
    (hconn.isPreconnected.subset_connectedComponentIn hx subset_rfl)]
  have hSb : manifoldInterior 2 S = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hS.boundary_eq.trans (by rw [hbd, inter_empty])))
  obtain ⟨C, rfl⟩ := hS.isTwoSided.exists_twoSidedCut hS.1.isCompact
  have := isConnected_iff_connectedSpace.1 hconn
  exact fun y => C.infinite_fundamentalGroup hor hSb hsph y

/-- An isomorphism of fundamental groups of closed Haken manifolds is induced by a homeomorphism
when cut sides are peripherally rigid and isomorphisms of fundamental groups give corresponding
cuts, along which the maps that induce the correspondence induce the isomorphism. -/
theorem exists_homeomorph_inducing_of_cuts
    (hrig : ∀ (M N : ClosedOrientedManifold 3), ConnectedSpace M.carrier →
      ConnectedSpace N.carrier → Chartwise.SpheresBoundBalls (univ : Set N.carrier) →
      ∀ k : N.carrier → ℝ, Chartwise.IsCompactSide k →
      {x | 0 ≤ k x} ≠ univ → Chartwise.SpheresBoundBalls {x | 0 < k x} →
      Chartwise.DiscsRetreat univ {x | 0 ≤ k x} → Chartwise.IsPeripherallyRigid M.carrier k)
    (hcut : ∀ (M N : ClosedOrientedManifold 3), ConnectedSpace M.carrier →
      ConnectedSpace N.carrier → IsIrreducible M.carrier → IsIrreducible N.carrier →
      letI := spaceHalfCharts M.carrier
      letI := spaceHalfCharts N.carrier
      haveI := isManifold_spaceHalfCharts M.carrier
      haveI := isManifold_spaceHalfCharts N.carrier
      ∀ (S : Set N.carrier) (hS : IsSmoothTwoSidedSurface S), IsConnected S → IsPi1Injective S →
        IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∀ (x : M.carrier) (y : N.carrier),
          ∀ (e : FundamentalGroup M.carrier x ≃* FundamentalGroup N.carrier y),
          ∃ (F : Set M.carrier) (hF : IsSmoothTwoSidedSurface F) (D : CutFrame F)
            (D' : CutFrame S) (g : F ≃ₜ S) (ε : F → Bool)
            (b : (D.surfaceBand hF.1).edge ≃ₜ (D'.surfaceBand hS.1).edge),
            IsConnected F ∧ IsPi1Injective F ∧
            IsEmpty (F ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsLocallyConstant ε ∧
            (∀ q, |(q.2 : ℝ)| = 1 →
              ∀ hq : (D.surfaceBand hF.1).band q ∈ (D.surfaceBand hF.1).edge,
              (b ⟨_, hq⟩ : N.carrier) =
                (D'.surfaceBand hS.1).band (g q.1, SurfaceBand.turn (ε q.1) q.2)) ∧
            ∃ Θ : BoundaryPathIso
              (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core)
              (ContinuousMap.inclusion (D'.surfaceBand hS.1).edge_subset_core) (b : C(_, _)),
            ∀ Φ : C(M.carrier, N.carrier),
              (∀ q, |(q.2 : ℝ)| ≤ 1 → Φ ((D.surfaceBand hF.1).band q) =
                (D'.surfaceBand hS.1).band (g q.1, SurfaceBand.turn (ε q.1) q.2)) →
              (∀ (x y : (D.surfaceBand hF.1).edge)
                (γ : Path.Homotopic.Quotient
                  (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core x)
                  (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core y))
                (hx : Φ x = b x) (hy : Φ y = b y),
                ((γ.map ⟨Subtype.val, continuous_subtype_val⟩).map Φ) =
                  ((Θ.toEquiv x y γ).map ⟨Subtype.val, continuous_subtype_val⟩).cast hx hy) →
              InducesOnFundamentalGroup Φ e.toMonoidHom)
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (hM : IsHaken M) (hN : IsHaken N)
    (hM₀ : manifoldBoundary 3 M = ∅) (hN₀ : manifoldBoundary 3 N = ∅)
    {x : M} {y : N} (e : FundamentalGroup M x ≃* FundamentalGroup N y) :
    ∃ h : M ≃ₜ N, InducesOnFundamentalGroup (h : C(M, N)) e.toMonoidHom := by
  have := hM.compactSpace
  have := hM.connectedSpace
  obtain ⟨M', hMc, ⟨φ⟩, hMb⟩ := hM.isIrreducible.exists_smoothModel hM.isOrientable hM₀
  obtain ⟨N', hNc, ⟨ψ⟩, hNb, S, hSs, hSconn, hinj, hSn⟩ := hN.exists_surfaceModel hN₀
  have he : PreservesPeripheralStructure e := by
    have h₁ : ∀ b : manifoldBoundary 3 M, False := fun b => (hM₀.le b.2).elim
    have h₂ : ∀ b : manifoldBoundary 3 N, False := fun b => (hN₀.le b.2).elim
    simp only [PreservesPeripheralStructure, peripheralStructure]
    ext C
    exact ⟨fun ⟨_, ⟨b, _⟩, _⟩ => (h₁ b).elim, fun ⟨b, _⟩ => (h₂ b).elim⟩
  refine exists_homeomorph_inducing_of_model he φ ψ fun e' _ => ?_
  let := spaceHalfCharts M'.carrier
  let := spaceHalfCharts N'.carrier
  have := isManifold_spaceHalfCharts M'.carrier
  have := isManifold_spaceHalfCharts N'.carrier
  obtain ⟨F, hF, D, D', g, ε, b, hFc, hFi, hFn, hε, hb, Θ, hΘ⟩ :=
    hcut M' N' hMc hNc (hM.isIrreducible.of_homeomorph φ) (hN.isIrreducible.of_homeomorph ψ) S hSs
      hSconn hinj hSn (φ x) (ψ y) e'
  have hMd : manifoldBoundary 3 M'.carrier = ∅ :=
    manifoldBoundary_eq_empty_iff.2 (manifoldInterior_eq_univ_of_chartedSpace (n := 3))
  have hNd : manifoldBoundary 3 N'.carrier = ∅ :=
    manifoldBoundary_eq_empty_iff.2 (manifoldInterior_eq_univ_of_chartedSpace (n := 3))
  obtain ⟨H, hHband, hHcore⟩ := CutFrame.exists_homeomorph_closed hMb hNb
    (hrig M' N' hMc hNc hNb) hFc.nonempty hSconn.nonempty hF hFi
    (hF.infinite_fundamentalGroup_component (hM.isOrientable.of_homeomorph φ) hMd hFc hFn)
    hSs hinj
    (hSs.infinite_fundamentalGroup_component (hN.isOrientable.of_homeomorph ψ) hNd hSconn hSn)
    D D' g hε b hb Θ
  exact ⟨H, hΘ H hHband hHcore⟩

end Canon

end
