import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutStep
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Induction
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Sides with hierarchies are peripherally rigid

Both kinds of cut of a hierarchy are cuts along two-sided surfaces, and chains of stages are
finite. Rigidity passes back from the cores of such cuts, so every proper side into which discs
retreat from an open set of an oriented manifold is peripherally rigid once chains of stages there
are finite, as they are in open sets of space in which spheres bound balls.

## Main results

* `Canon.Chartwise.isPeripherallyRigid_of_chains`
* `Canon.Chartwise.isPeripherallyRigid_of_discsRetreat`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

open PolygonScheme

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A proper compact side into which discs retreat from an open set of a connected oriented
manifold is peripherally rigid for every connected oriented manifold, when chains of stages in the
set are finite. -/
theorem isPeripherallyRigid_of_chains {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [SigmaCompactSpace N] [ConnectedSpace N] (oM : ManifoldOrientation (𝓡 3) M)
    (oN : ManifoldOrientation (𝓡 3) N) {O : Set N} {h : N → ℝ}
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle), ¬ ∀ n, IsStageChain O s g n)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) :
    IsPeripherallyRigid M h := by
  refine isPeripherallyRigid_of_steps oN
    (fun k k₁ e τ hk hc hbk he hcut hr₁ =>
      isPeripherallyRigid_of_handleCut
        (fun _ _ _ _ _ D hv hb hi hk hkne hc _ hS hp hm hk' e hr =>
          isPeripherallyRigid_of_cutCore oM oN hv hb hi hk hkne hc hS hp hm D hk' e hr)
        hk hc hbk he hcut hr₁)
    ?_ hchain hh hb hsub hr hne
  intro k k' _ _ S D hval hbd hinv hs hS hinj hSb hk' _ hset hr'
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hs.isCompactSide.isCompact
  obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
  obtain ⟨x, hx⟩ := hs.nonempty_edge
  exact isPeripherallyRigid_of_cutCore oM oN hval hbd hinv hs.isCompactSide
    (hs.isCompactSide.ne_univ_of_zero hx) hs.isConnected hS hinj hSb D
    hk' ⟨(Φ.trans (IsEmbedding.subtypeVal.homeomorphImage _)).trans
      (Homeomorph.setCongr hset.symm)⟩ hr'

/-- A compact side into which discs retreat from an open set of space in which spheres bound balls
is peripherally rigid for every connected oriented manifold. -/
theorem isPeripherallyRigid_of_discsRetreat (oM : ManifoldOrientation (𝓡 3) M)
    {O : Set (EuclideanSpace ℝ (Fin 3))} {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hO : IsOpen O) (hOb : SpheresBoundBalls O)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) :
    IsPeripherallyRigid M h :=
  isPeripherallyRigid_of_chains oM (standardOrientation 3) (not_forall_isStageChain hO hOb) hh hb
    hsub hr hh.ne_univ

end Canon.Chartwise

end
