import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryDisc

/-!
# Innermost discs in the boundary

When some boundary circle of a smooth two-sided surface bounds a disc in the boundary of the
manifold, some disc in the boundary meets the surface exactly in its rim: an innermost one.

## Main results

* `isOpen_image_openDisc`: the inside of an embedded disc is open in a surface and lies in its
  interior.
* `IsSmoothTwoSidedSurface.exists_isBoundaryDisc`: the innermost disc.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- The inside of an injectively mapped disc is open in a surface and consists of interior
points. -/
theorem isOpen_image_openDisc {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) {f : planeDisc → X} (hf : Continuous f)
    (hinj : Function.Injective f) :
    IsOpen (f '' {p | ‖p.1‖ < 1}) ∧ f '' {p | ‖p.1‖ < 1} ⊆ manifoldInterior 2 X := by
  classical
  let F : EuclideanSpace ℝ (Fin 2) → X := fun v =>
    if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then f ⟨v, h⟩ else f ⟨0, by simp⟩
  have hF : ∀ p : planeDisc, F p = f p := fun p => dif_pos p.2
  have hb : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun p => (hF p).symm
  have himg : F '' ball 0 1 = f '' {p | ‖p.1‖ < 1} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hb hv⟩, mem_ball_zero_iff.1 hv, (hF ⟨v, hb hv⟩).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, mem_ball_zero_iff.2 hp, hF p⟩
  rw [← himg]
  refine isOpen_image_and_subset_manifoldInterior hX isOpen_ball (hFc.mono hb) fun v hv w hw h => ?_
  rw [hF ⟨v, hb hv⟩, hF ⟨w, hb hw⟩] at h
  exact congrArg Subtype.val (hinj h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A smooth two-sided surface meets the boundary in finitely many connected pieces. -/
theorem IsSmoothTwoSidedSurface.finite_boundaryComponents {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) :
    (connectedComponentIn (Subtype.val ⁻¹' S) ''
      (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M))).Finite := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1
    isClosed_manifoldBoundary.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (hS.1.preimage continuous_subtype_val).isCompact
  have hK : HasArcs K := hS.isProperlyEmbeddedSurface.hasArcs_preimage_boundary
  have := hK.locallyConnectedSpace
  have hopen : ∀ p : K, IsOpen (connectedComponent p) := fun _ => isOpen_connectedComponent
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : K => connectedComponent y)
    hopen fun y _ => mem_iUnion.2 ⟨y, mem_connectedComponent⟩
  refine (t.finite_toSet.image fun y : K => connectedComponentIn K y).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨x, hx⟩ : K)))
  refine ⟨y, hy, ?_⟩
  dsimp only
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image y.2,
    connectedComponent_eq hxy]

/-- If a boundary circle of a smooth two-sided surface bounds a disc in the boundary, some disc
in the boundary meets the surface exactly in its rim. -/
theorem IsSmoothTwoSidedSurface.exists_isBoundaryDisc {S : Set M}
    (hS : IsSmoothTwoSidedSurface S)
    (hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M))
    {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S)
    (hdisc : BoundsDiscIn univ (connectedComponentIn (Subtype.val ⁻¹' S) z)) :
    ∃ g : planeDisc → M, IsBoundaryDisc S g := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  let pieces : (planeDisc → manifoldBoundary 3 M) → Set (Set (manifoldBoundary 3 M)) := fun g =>
    connectedComponentIn K '' (K ∩ g '' {p | ‖p.1‖ < 1})
  suffices key : ∀ n : ℕ, ∀ (g : planeDisc → manifoldBoundary 3 M) (w : manifoldBoundary 3 M),
      IsEmbedding g → w ∈ K → g '' {p | ‖p.1‖ = 1} = connectedComponentIn K w →
      (pieces g).ncard ≤ n → ∃ g : planeDisc → M, IsBoundaryDisc S g by
    obtain ⟨g, hg, -, hgr⟩ := hdisc
    exact key _ g z hg hz hgr le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g w hg hw hgr hn
    rcases (K ∩ g '' {p | ‖p.1‖ < 1}).eq_empty_or_nonempty with he | ⟨a, haK, q, hq, rfl⟩
    · refine ⟨fun p => g p, IsEmbedding.subtypeVal.comp hg,
        range_subset_iff.2 fun p => (g p).2, ?_⟩
      ext p
      refine ⟨fun hp => ((mem_closedBall_zero_iff.1 p.2).eq_or_lt).resolve_right fun h =>
        eq_empty_iff_forall_notMem.1 he _ ⟨hp, mem_image_of_mem g h⟩, fun hp => ?_⟩
      exact (connectedComponentIn_subset K w) (hgr ▸ mem_image_of_mem g hp)
    -- a circle inside bounds a smaller disc
    obtain ⟨c, hc, hcr⟩ := hS.isProperlyEmbeddedSurface.exists_boundary_circle (z := g q) haK
    set C := connectedComponentIn K (g q)
    have hCg : C ⊆ g '' {p | ‖p.1‖ < 1} := by
      have hopen : IsPreconnected C := isPreconnected_connectedComponentIn
      have hrim : Disjoint C (g '' {p | ‖p.1‖ = 1}) := by
        rw [hgr, disjoint_left]
        intro x hxC hxw
        have : g q ∈ connectedComponentIn K w := by
          rw [connectedComponentIn_eq hxw, ← connectedComponentIn_eq hxC]
          exact mem_connectedComponentIn haK
        rw [← hgr] at this
        obtain ⟨p, hp, hpq⟩ := this
        exact hq.ne (hg.injective hpq ▸ hp)
      have hX := hS.isProperlyEmbeddedSurface
      have h1 := (isOpen_image_openDisc hsur hg.continuous hg.injective).1
      refine hopen.subset_left_of_subset_union h1
        (isCompact_range hg.continuous).isClosed.isOpen_compl ?_ (fun x hx => ?_)
        ⟨g q, mem_connectedComponentIn haK, mem_image_of_mem g hq⟩
      · exact disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)
      · by_cases hxr : x ∈ range g
        · obtain ⟨p, rfl⟩ := hxr
          exact .inl (mem_image_of_mem g ((mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h =>
            disjoint_left.1 hrim hx (mem_image_of_mem g h)))
        · exact .inr hxr
    have hpre : ∀ u, ∃ p : planeDisc, ‖p.1‖ < 1 ∧ g p = c u := fun u =>
      hCg (hcr ▸ mem_range_self u)
    choose b hb1 hb using hpre
    have hbc : Continuous b := hg.continuous_iff.2 (by
      rw [show g ∘ b = c from funext hb]; exact c.continuous)
    have hbi : Function.Injective b := fun u v h => hc.injective (by rw [← hb, ← hb, h])
    obtain ⟨F, hF, -, hFr⟩ := boundsDiscIn_univ_closedBall hbc hbi
    have hFb : ∀ p, ‖(F p).1‖ < 1 := fun p => by
      rcases (mem_closedBall_zero_iff.1 p.2).eq_or_lt with hp | hp
      · obtain ⟨u, hu⟩ : F p ∈ range b := hFr ▸ mem_image_of_mem F hp
        exact hu ▸ hb1 u
      · have h := (isOpen_image_openDisc isTopologicalManifoldWithBoundary_closedBall hF.continuous
          hF.injective).2 (mem_image_of_mem F hp)
        exact (mem_closedBall_zero_iff.1 (F p).2).lt_of_ne fun h1 =>
          (mem_manifoldBoundary_closedBall_iff.2 h1) h
    have hrim' : (g ∘ F) '' {p | ‖p.1‖ = 1} = C := by
      rw [image_comp, hFr, ← range_comp, show g ∘ b = c from funext hb, hcr]
    have hfin : (pieces g).Finite :=
      hS.finite_boundaryComponents.subset (image_mono inter_subset_left)
    have hlt : pieces (g ∘ F) ⊂ pieces g := by
      refine ssubset_iff_subset_ne.2 ⟨image_mono ?_, fun h => ?_⟩
      · rintro x ⟨hxK, p, -, rfl⟩
        exact ⟨hxK, mem_image_of_mem g (hFb p)⟩
      · have hC : C ∈ pieces g := mem_image_of_mem _ ⟨haK, mem_image_of_mem g hq⟩
        rw [← h] at hC
        obtain ⟨x, ⟨hxK, p, hp, rfl⟩, hxC⟩ := hC
        have hxC' : (g ∘ F) p ∈ C := hxC ▸ mem_connectedComponentIn hxK
        rw [← hrim'] at hxC'
        obtain ⟨p', hp', he⟩ := hxC'
        rw [(hg.comp hF).injective he] at hp'
        exact hp.ne hp'
    exact ih _ ((ncard_lt_ncard hlt hfin).trans_le hn) (g ∘ F) (g q) (hg.comp hF) haK hrim' le_rfl

end Canon

end
