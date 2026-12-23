import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TransversePair
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Nonseparating bands

A closed oriented surface that is not simply connected has a band whose core does not separate,
and the class of such a core has infinite order.

## Main results

* `Canon.ClosedOrientedManifold.exists_nonseparating_band`
* `Canon.IsAnnularBand.not_isOfFinOrder_coreLoop`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

/-- A closed oriented surface that is not simply connected has a nonseparating band. -/
theorem ClosedOrientedManifold.exists_nonseparating_band
    (hS : ¬ SimplyConnectedSpace S.carrier) :
    ∃ e : ℝ × ℝ → S.carrier, IsAnnularBand (𝓡 2) e ∧
      IsPreconnected (range fun t : ℝ => e (t, 0))ᶜ := by
  obtain ⟨n, φ, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  have hn : homTwoCard S.carrier = 2 ^ (2 * n) :=
    (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface n)
  have hg : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h0 => hS <| by
    subst h0
    have : SecondCountableTopology S.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
    obtain ⟨ψ⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace)
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) (by simpa using hn)
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      simplyConnectedSpace_sphere (by simp)
    exact ψ.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f, hf⟩ := exists_circleMap_no_lift hg hn
  obtain ⟨γ, -, hγ⟩ := exists_nonseparating_curve_of_no_lift S (Classical.arbitrary S.carrier) f hf
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band_subset S.orientation isOpen_univ (subset_univ _)
  exact ⟨e, he, by rwa [show (fun t : ℝ => e (t, 0)) = γ from funext hcore]⟩

/-- The core of a nonseparating band in a closed oriented surface that is not simply connected has
infinite order. -/
theorem IsAnnularBand.not_isOfFinOrder_coreLoop {e : ℝ × ℝ → S.carrier}
    (he : IsAnnularBand (𝓡 2) e) (hS : ¬ SimplyConnectedSpace S.carrier)
    (hsep : IsPreconnected (range fun t : ℝ => e (t, 0))ᶜ) :
    ¬ IsOfFinOrder (FundamentalGroup.fromPath (.mk he.coreLoop)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := (isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) S.orientation
    (e (0, 0))).1
  intro hfin
  have h1 : FundamentalGroup.fromPath (.mk he.coreLoop) = 1 := (isOfFinOrder_iff_eq_one _).1 hfin
  obtain ⟨F, hF, hFi, hFc⟩ := he.exists_singularDisc (Path.Homotopic.Quotient.exact h1)
  have hX : HasPlaneCharts S.carrier := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, by simp⟩
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hX hF hFi
  have hc : G '' sphere 0 1 = range fun t : ℝ => e (t, 0) :=
    hGs.trans (hFc.trans he.range_coreLoop)
  set K := G '' closedBall 0 1
  have hK : IsClosed K := hG.isCompact_image.isClosed
  -- the disc is not the whole surface
  have hne : Kᶜ.Nonempty := nonempty_compl.2 fun hu => hS <| by
    let g : closedBall (0 : ℂ) 1 → S.carrier := fun z => G z
    have hb : Bijective g := ⟨fun z w h => Subtype.ext (hG.injOn z.2 w.2 h), fun y => by
      obtain ⟨z, hz, rfl⟩ := hu.ge (mem_univ y)
      exact ⟨⟨z, hz⟩, rfl⟩⟩
    let ψ : closedBall (0 : ℂ) 1 ≃ₜ S.carrier := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective g hb) hG.continuousOn.domRestrict
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have := ψ.symm.toHomotopyEquiv.simplyConnectedSpace
    exact this
  obtain ⟨x, hx, hx'⟩ := hsep _ _ (hG.isOpen_image_ball hX) hK.isOpen_compl
    (fun y hy => by
      by_cases hyK : y ∈ K
      · obtain ⟨z, hz, rfl⟩ := hyK
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
        · exact Or.inl ⟨z, mem_ball_zero_iff.2 h, rfl⟩
        · exact absurd (hc.le ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩) hy
      · exact Or.inr hyK)
    (by
      refine ⟨G 0, ?_, 0, mem_ball_self one_pos, rfl⟩
      intro h
      obtain ⟨z, hz, hz0⟩ := hc.ge h
      rw [hG.injOn (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one) hz0] at hz
      simp at hz)
    (hne.imp fun y hy => ⟨fun h => hy (image_mono sphere_subset_closedBall (hc.ge h)), hy⟩)
  exact hx'.2 (image_mono ball_subset_closedBall hx'.1)

end Canon
