import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscSurface
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscComponent

/-!
# Rigidity along a disc cut

The disc of a meridian chart of a connected compact side is a surface to cut along, with core
homeomorphic to the cut side; so rigidity passes back along the disc cut when it passes back from
cores.

## Main results

* `Canon.Chartwise.isPeripherallyRigid_of_handleCut`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N]

/-- Rigidity passes back along a disc cut of a connected side when it passes back from the core
of a two-sided π₁-injective surface whose components meet the edge. -/
theorem isPeripherallyRigid_of_handleCut
    (hcore : ∀ (k k' : N → ℝ)
      [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
      (S : Set {x // 0 ≤ k x}) (D : CutFrame S),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      IsCompactSide k → {x | 0 ≤ k x} ≠ univ → IsConnected {x | 0 ≤ k x} →
      SpheresBoundBalls {x | 0 < k x} → IsSmoothTwoSidedSurface S → IsPi1Injective S →
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty) →
      IsCompactSide k' → Nonempty (D.cutCore ≃ₜ {x // 0 ≤ k' x}) →
      IsPeripherallyRigid M k' → IsPeripherallyRigid M k)
    {k k₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ} (hk : IsCompactSide k)
    (hc : IsConnected {x | 0 ≤ k x}) (hb : SpheresBoundBalls {x | 0 < k x})
    (he : IsMeridianChart k e) (hcut : IsHandleCut k e τ k₁) (hr : IsPeripherallyRigid M k₁) :
    IsPeripherallyRigid M k := by
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hk.exists_sideManifold
  obtain ⟨S, D, hS, hinj, hSb, hΦ, -⟩ := hcut.exists_cutFrame_disc he hk hval hbd hinv
  have hne : {x | 0 ≤ k x} ≠ univ := hk.ne_univ_of_zero (x := e ((1 : ℂ), (0 : ℝ)))
    ((he.eq_zero_iff _ (he.disc_subset ⟨by simp, mem_singleton _⟩)).2 (by simp))
  exact hcore k k₁ S D hval hbd hinv hk hne hc hb hS hinj hSb (hcut.isCompactSide he hk) hΦ hr

end Canon.Chartwise
