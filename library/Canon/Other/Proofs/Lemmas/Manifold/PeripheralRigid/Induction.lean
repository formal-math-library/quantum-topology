import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscComponent

/-!
# Rigidity along a hierarchy

A proper compact side into which discs retreat from an open set of an oriented manifold is
peripherally rigid, once rigidity passes back along disc cuts of connected sides and along cuts by
bounded π₁-injective surfaces, and chains of stages are finite; at the end of the hierarchy are
balls. The property that passes along the hierarchy is rigidity of every component.

## Main results

* `Canon.Chartwise.isPeripherallyRigid_of_steps`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  {O : Set N} {h : N → ℝ}

/-- A side into which discs retreat from `O` is peripherally rigid when rigidity passes back along
disc cuts of connected sides and along cuts of stages by bounded π₁-injective surfaces, and chains
of stages are finite. -/
theorem isPeripherallyRigid_of_steps (oN : ManifoldOrientation (𝓡 3) N)
    (hdisc : ∀ (k k₁ : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ),
      IsCompactSide k → IsConnected {x | 0 ≤ k x} → SpheresBoundBalls {x | 0 < k x} →
      IsMeridianChart k e → IsHandleCut k e τ k₁ → IsPeripherallyRigid M k₁ →
      IsPeripherallyRigid M k)
    (hsurf : ∀ (k k' : N → ℝ)
      [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
      (S : Set {x // 0 ≤ k x}) (D : CutFrame S),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      IsStage O k → IsSmoothTwoSidedSurface S → IsPi1Injective S →
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty) →
      IsCompactSide k' → SpheresBoundBalls {x | 0 < k' x} →
      {x | 0 ≤ k' x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x} →
      IsPeripherallyRigid M k' → IsPeripherallyRigid M k)
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle), ¬ ∀ n, IsStageChain O s g n)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) :
    IsPeripherallyRigid M h :=
  property_of_steps (fun _ _ hk hh hr Φ => hr.of_side_homeomorph hk hh Φ)
    (fun _ hk hne hr => .of_hasComponentsWith hk hne hr) oN
    (fun _ _ hk hb hc h0 hs => hk.isPeripherallyRigid_of_sphere_mem_edge hb hc h0 hs)
    hdisc hsurf hchain hh hb hsub hr hne

end Canon.Chartwise
