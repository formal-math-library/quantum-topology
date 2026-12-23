import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSideOfRim
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedDiscMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.SidedPart
import Canon.Other.Proofs.Lemmas.Topology.SphereFrontier

/-!
# Filling a piece without crossings

In a taut child with sutures the rim of a piece of a disc without crossings bounds a disc in the
edge off the sutures. As the manifold is simply connected, the piece and this disc bound a part of
the child on one side of the piece, and loops in that part that die in the manifold die in it.

## Main definitions

* `Canon.Sutured.Frame.IsFilling`

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_exists_filling`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- `W` fills the piece `K` at width `δ` on the side `0 ≤ s * Im disc` by a part of the cut, all
whose sutured signs on the edge of the cut are that of `σ`. -/
structure Frame.IsFilling (F : Frame O P) (φ : N → ℂ) (K : Set N) (s σ δ : ℝ) (W : Set N) :
    Prop where
  isClosed : IsClosed W
  subset_cut : W ⊆ {y | 0 ≤ P.cutHeight φ δ y}
  subset : K ∩ {y | 0 ≤ P.cutHeight φ δ y} ⊆ W
  subset_component : ∀ x ∈ K, W ⊆ connectedComponentIn (P.openCut φ) x
  /-- Near the piece the filling is one side of the disc. -/
  eventually_near : ∀ x ∈ K, 0 ≤ P.cutHeight φ δ x →
    ∀ᶠ y in 𝓝 x, 0 ≤ P.cutHeight φ δ y → (y ∈ W ↔ 0 ≤ s * (F.disc y).im)
  /-- Elsewhere it is locally constant in the cut. -/
  eventually_off : ∀ x, 0 ≤ P.cutHeight φ δ x → x ∉ K →
    ∀ᶠ y in 𝓝 x, 0 ≤ P.cutHeight φ δ y → (y ∈ W ↔ x ∈ W)
  sign_pos : ∀ y ∈ W, P.cutHeight φ δ y = 0 → 0 < σ * P.cutSign φ y
  discsRetreat : Chartwise.DiscsRetreat univ W

namespace Frame.IsTransversal

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {F : Frame O P} (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

/-- At small widths each piece without crossings off the cores has a filling. -/
theorem eventually_exists_filling (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ discSet P F.core F.disc ∩ P.openCut φ,
      (∀ i, Disjoint (F.openPiece φ z)
        {y | F.core i y = 0}) →
      (∀ y ∈ F.openPiece φ z,
        P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0) →
      (F.openPiece φ z ∩
        {y | 0 ≤ P.cutHeight φ δ y}).Nonempty →
      ∃ s σ : ℝ, (s = 1 ∨ s = -1) ∧ (σ = 1 ∨ σ = -1) ∧ ∃ W,
        F.IsFilling φ (F.openPiece φ z) s σ δ W := by
  obtain ⟨ε, -, hε⟩ := hφ.exists_isAdmissibleWidth one_pos
  obtain ⟨η, hη, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε.1 hη), hpos.eventually_exists_rim hφ,
    hpos.eventually_component_eq hφ] with δ hδ hrim hcomp z hz hfree hcross ⟨x₀, hx₀K, hx₀⟩
  have hw : P.IsAdmissibleWidth φ δ :=
    ⟨hδ.1, fun d hd => hε.2 d ⟨hd.1, hd.2.trans (hδ.2.trans (min_le_left _ _))⟩⟩
  have := Manifold.metrizableSpace (𝓡 3) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set S := discSet P F.core F.disc
  set K := F.openPiece φ z
  set Kδ := K ∩ {y | 0 ≤ P.cutHeight φ δ y}
  have hKS : K ⊆ S ∩ P.openCut φ := connectedComponentIn_subset _ _
  obtain ⟨g, hg, hgi, hgr⟩ := hrim z hz hfree ⟨x₀, hx₀K, hx₀⟩
  -- the child of the piece
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hw hx₀
  obtain ⟨hQt, hQne⟩ := hchild Q ⟨δ, hQ⟩
  have hKC : ∀ x ∈ K, K ⊆ connectedComponentIn (P.openCut φ) x := fun x hx => by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hx fun y hy => (hKS hy).2
  have hQside : Q.side = connectedComponentIn (P.openCut φ) x₀ ∩
      {y | 0 ≤ P.cutHeight φ δ y} := hQs.trans (hcomp x₀ hx₀)
  obtain ⟨U, hU, hQU, hUe⟩ := hQ.2.2.1
  have hloc : ∀ y ∈ U, 0 ≤ P.cutHeight φ δ y → y ∈ Q.side := fun y hy h =>
    show 0 ≤ Q.height y from hUe hy ▸ h
  have hgQ : MapsTo g (closedBall 0 1) Q.side := fun w hw' => by
    have h := hgi.subset (mem_image_of_mem g hw')
    exact hQside ▸ ⟨hKC x₀ hx₀K h.1, h.2⟩
  have hrimQ : MapsTo g (sphere 0 1) (Q.edge \ Q.sutures) := fun w hw' => by
    have h := hgr.subset (mem_image_of_mem g hw')
    have he : g w ∈ Q.edge := by
      rw [hQ.edge_eq]
      exact ⟨hgQ (sphere_subset_closedBall hw'), h.2⟩
    exact ⟨he, fun hs => hcross _ h.1 h.2 ((hQ.sutures_eq ▸ hs : g w ∈ Q.edge ∩ _).2)⟩
  obtain ⟨D, hD, hDm, hDrim⟩ := hQt.exists_disc_edge hN hQne hg.continuousOn hgQ
    (hg.injOn.mono sphere_subset_closedBall) hrimQ
  have hDe : MapsTo D (closedBall 0 1) Q.edge := fun w hw' => (hDm hw').1
  have hrimK : D '' sphere 0 1 = K ∩ {y | P.cutHeight φ δ y = 0} := hDrim.trans hgr
  -- near a point of the piece the disc is where its imaginary part vanishes
  have hnear : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ P.openCut φ ∧ ((F.disc y).im = 0 → y ∈ K) :=
    fun x hx => eventually_mem_openPiece hφ.contMDiff.continuous hx hfree
  have him0 : ∀ y ∈ K, (F.disc y).im = 0 := fun y hy => by
    simp [show F.disc y = 1 from (hKS hy).1.2]
  -- the two sides along the rim
  set A : Set N := {y | 0 < (F.disc y).im}
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞
      fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im) :=
    ((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff).prodMk_space
      (Complex.imCLM.contMDiff.comp F.contMDiff)
  have hsides : ∀ x ∈ D '' sphere 0 1, ∃ V ∈ 𝓝 x,
      IsPreconnected ((V ∩ Q.edge ∩ A) \ D '' sphere 0 1) ∧
      IsPreconnected ((V ∩ Q.edge ∩ Aᶜ) \ D '' sphere 0 1) := by
    rw [hrimK]
    rintro x ⟨hxK, hx0⟩
    have hxu : Piece.cutGauge φ x * P.height x = δ := sub_eq_zero.1 hx0
    have hsurj := (hreg x (hKS hxK).1.1.1 (hxu ▸ hδ.1)
      (hxu.le.trans (hδ.2.trans (min_le_right _ _)))).2.2.1 (hKS hxK).1
    have hxQ : x ∈ Q.side := by
      rw [hQside]
      exact ⟨hKC x₀ hx₀K hxK, hx0.ge⟩
    obtain ⟨V, hV, hxV, hVU, -, -, hbox⟩ := exists_submersion_box hu hsurj
      (inter_mem (hnear x hxK) (hU.mem_nhds (hQU hxQ)))
    refine ⟨V, hV.mem_nhds hxV, ?_⟩
    have hVQ : ∀ y ∈ V, y ∈ Q.edge ↔ Piece.cutGauge φ y * P.height y = δ := by
      intro y hy
      rw [hQ.edge_eq]
      exact ⟨fun h => sub_eq_zero.1 h.2, fun h =>
        ⟨hloc y (hVU hy).2 (le_of_eq (sub_eq_zero.2 h).symm), sub_eq_zero.2 h⟩⟩
    have hset : ∀ (B : Set ℝ) (A' : Set N), (∀ y ∈ V, y ∈ A' → (F.disc y).im ≠ 0 →
        (F.disc y).im ∈ B) → (∀ y ∈ V, (F.disc y).im ∈ B → y ∈ A' ∧ (F.disc y).im ≠ 0) →
        (V ∩ Q.edge ∩ A') \ (K ∩ {y | P.cutHeight φ δ y = 0}) =
          V ∩ (fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im)) ⁻¹' ({δ} ×ˢ B) := by
      intro B A' h1 h2
      ext y
      constructor
      · rintro ⟨⟨⟨hy, hye⟩, hyA⟩, hyn⟩
        have hyu := (hVQ y hy).1 hye
        refine ⟨hy, hyu, h1 y hy hyA fun h => hyn ⟨(hVU hy).1.2 h, sub_eq_zero.2 hyu⟩⟩
      · rintro ⟨hy, hyu, hyB⟩
        exact ⟨⟨⟨hy, (hVQ y hy).2 hyu⟩, (h2 y hy hyB).1⟩,
          fun h => (h2 y hy hyB).2 (him0 y h.1)⟩
    constructor
    · rw [hset (Ioi 0) A (fun y _ h _ => h) fun y _ h => ⟨h, ne_of_gt h⟩]
      exact (hbox _ ((convex_singleton δ).prod (convex_Ioi 0))).1
    · rw [hset (Iio 0) Aᶜ
        (fun y _ (h : ¬ 0 < (F.disc y).im) h' => lt_of_le_of_ne (not_lt.1 h) h')
        fun y _ h => ⟨fun h' : 0 < (F.disc y).im => lt_asymm h' h, ne_of_lt h⟩]
      exact (hbox _ ((convex_singleton δ).prod (convex_Iio 0))).1
  obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ D '' sphere 0 1, ∀ᶠ y in 𝓝 x,
      y ∈ Q.edge → y ∉ D '' sphere 0 1 →
        (y ∈ D '' closedBall 0 1 ↔ 0 < s * (F.disc y).im) := by
    rcases hD.exists_side_of_rim Q.hasPlaneCharts_edge hDe hsides with h | h
    · exact ⟨1, .inl rfl, fun x hx => (h x hx).mono fun y hy he hr =>
        (hy he hr).trans (by simp [A])⟩
    · refine ⟨-1, .inr rfl, fun x hx => ?_⟩
      have hxK : x ∈ K := (hrimK ▸ hx : x ∈ K ∩ _).1
      filter_upwards [h x hx, hnear x hxK] with y hy hy' he hr
      refine (hy he hr).trans ?_
      simp only [A, mem_ofPred_eq, not_lt, neg_mul, one_mul, neg_pos]
      exact ⟨fun h0 => lt_of_le_of_ne h0 fun h1 => hr (hrimK ▸
        ⟨hy'.2 h1, (hQ.edge_eq ▸ he : y ∈ Q.side ∩ _).2⟩), le_of_lt⟩
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the filling
  set B : Set N := {y | 0 < s * (F.disc y).im}
  have hgi' : g '' closedBall 0 1 = Kδ := hgi
  have hKδc : IsClosed Kδ := hgi' ▸ hg.isCompact_image.isClosed
  have hKδs : Kδ ⊆ Q.side := fun y hy => hQside ▸ ⟨hKC x₀ hx₀K hy.1, hy.2⟩
  have hzero : ∀ y ∈ Q.side, y ∈ Kδ ↔ y ∈ K := fun y hy =>
    ⟨fun h => h.1, fun h => ⟨h, (hQside.subset hy).2⟩⟩
  have hA : ∀ᶠ x in 𝓝ˢ Kδ, 0 ≤ Q.height x → x ∉ Kδ →
      ∀ᶠ y in 𝓝 x, 0 ≤ Q.height y → (y ∈ B ↔ x ∈ B) := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    filter_upwards [hnear x hx.1] with y hy hyQ hyn
    have hne : (F.disc y).im ≠ 0 := fun h => hyn ((hzero y hyQ).2 (hy.2 h))
    have hsne : s * (F.disc y).im ≠ 0 :=
      mul_ne_zero (fun h => by simp [h] at hss) hne
    have hc : Continuous fun v => s * (F.disc v).im :=
      continuous_const.mul (Complex.continuous_im.comp F.contMDiff.continuous)
    rcases lt_or_gt_of_ne hsne with h | h
    · exact (hc.continuousAt.eventually_lt_const h).mono fun v hv _ =>
        iff_of_false (not_lt.2 (le_of_lt hv)) (not_lt.2 h.le)
    · exact (hc.continuousAt.eventually_const_lt h).mono fun v hv _ => iff_of_true hv h
  have hedgeT : Kδ ∩ {x | Q.height x = 0} = D '' sphere 0 1 := by
    rw [hrimK]
    ext y
    refine ⟨fun h => ⟨h.1.1, (hQ.edge_eq ▸ h.2 : y ∈ Q.side ∩ _).2⟩, fun h => ?_⟩
    refine ⟨⟨h.1, h.2.ge⟩, (hQ.edge_eq ▸ ⟨hKδs ⟨h.1, h.2.ge⟩, h.2⟩ : y ∈ Q.edge)⟩
  obtain ⟨W, hWc, hWs, hKW, hWe, hWA, hWloc⟩ := exists_sidedPart (A := B)
    (E := D '' closedBall 0 1) Q.continuous_height
    (hQ.isConnected_edge hφ hm hE).isPreconnected hKδc hKδs
    (hgi' ▸ hg.isPreconnected_image)
    (hedgeT ▸ ((NormedSpace.sphere_nonempty.2 zero_le_one).image D)) hA
    (fun x hx hxn => by
      obtain ⟨V, hV, hVe⟩ := hD.exists_isOpen_inter_eq Q.hasPlaneCharts_edge hDe
      by_cases hxD : x ∈ D '' closedBall 0 1
      · have hxb : x ∈ D '' ball 0 1 := by
          rw [← ball_union_sphere, image_union] at hxD
          exact hxD.resolve_right fun h => hxn (hedgeT ▸ h : x ∈ Kδ ∩ _).1
        filter_upwards [hV.mem_nhds (hVe.ge hxb).2] with y hy hy0
        exact iff_of_true (image_mono ball_subset_closedBall (hVe.subset ⟨hy0, hy⟩)) hxD
      · filter_upwards [hD.isCompact_image.isClosed.isOpen_compl.mem_nhds hxD] with y hy _
        exact iff_of_false hy hxD)
    (fun x hx hx0 => (hside x (hedgeT ▸ ⟨hx, hx0⟩)).mono fun y hy hy0 hyn =>
      hy hy0 fun h => hyn (hedgeT ▸ h : y ∈ Kδ ∩ _).1)
  have hWedge : ∀ y ∈ W, P.cutHeight φ δ y = 0 → y ∈ D '' closedBall 0 1 := fun y hy hy0 => by
    have he : y ∈ Q.edge := hQ.edge_eq ▸ ⟨hWs hy, hy0⟩
    by_cases hyK : y ∈ Kδ
    · exact image_mono sphere_subset_closedBall (hedgeT ▸ ⟨hyK, he⟩)
    · exact (hWe y he hyK).1 hy
  -- its frontier is a sphere
  obtain ⟨e⟩ := hg.nonempty_homeomorph_sphere_union hD hDrim.symm fun w hw' hwD => by
    obtain ⟨v, hv, hvw⟩ := hwD
    have hmem : g w ∈ D '' sphere 0 1 :=
      hedgeT ▸ ⟨hgi'.subset (mem_image_of_mem g hw'), hvw ▸ hDe hv⟩
    obtain ⟨r, hr, hrw⟩ := hDrim.subset hmem
    exact mem_sphere_zero_iff_norm.1 (hg.injOn (sphere_subset_closedBall hr) hw' hrw ▸ hr)
  have hEW : g '' closedBall 0 1 ∪ D '' closedBall 0 1 ⊆ W := by
    refine union_subset (hgi ▸ hKW) ?_
    rintro _ ⟨w, hw', rfl⟩
    by_cases h : D w ∈ Kδ
    exacts [hKW h, (hWe _ (hDe hw') h).2 (mem_image_of_mem D hw')]
  have hfr : frontier W ⊆ g '' closedBall 0 1 ∪ D '' closedBall 0 1 := by
    intro y hy
    by_contra hn
    rw [hgi, mem_union, not_or] at hn
    have hyW : y ∈ W := hWc.frontier_subset hy
    have hpos' : 0 < Q.height y := lt_of_le_of_ne (hWs hyW) fun h =>
      hn.2 ((hWe y h.symm hn.1).1 hyW)
    refine hy.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hWloc y (hWs hyW) hn.1,
      (isOpen_lt continuous_const Q.continuous_height).mem_nhds hpos'] with v hv hv'
    exact (hv (le_of_lt hv')).2 hyW
  have hret : Chartwise.DiscsRetreat univ W :=
    Chartwise.discsRetreat_of_frontier_subset_sphere hWc
      (hg.isCompact_image.union hD.isCompact_image).isClosed hEW hfr e
  -- the sign on the disc in the edge
  have hc := (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ y ∈ D '' closedBall 0 1, 0 < σ * P.cutSign φ y := by
    have hne : ∀ y ∈ D '' closedBall 0 1, P.cutSign φ y ≠ 0 := by
      rintro _ ⟨w, hw', rfl⟩ h
      exact (hDm hw').2 (hQ.sutures_eq ▸ ⟨(hDm hw').1, h⟩)
    rcases hD.isPreconnected_image.subset_or_subset (isOpen_lt continuous_const hc)
      (isOpen_lt hc continuous_const)
      (disjoint_left.2 fun y (h : 0 < P.cutSign φ y) (h' : P.cutSign φ y < 0) => lt_asymm h h')
      (fun y hy => (hne y hy).lt_or_gt.symm) with h | h
    · exact ⟨1, .inl rfl, fun y hy => by simpa using h hy⟩
    · exact ⟨-1, .inr rfl, fun y hy => by simpa using h hy⟩
  refine ⟨s, σ, hs, hσ, W, hWc, hWs.trans hQ.cutHeight_nonneg, hKW, fun x hx y hy => ?_,
    fun x hx hx0 => ?_, fun x hx hxn => ?_, fun y hy hy0 => hsign y (hWedge y hy hy0), hret⟩
  · rw [← connectedComponentIn_eq (hKC x₀ hx₀K hx)]
    exact (hQside.subset (hWs hy)).1
  · have hxQ : x ∈ Q.side := hQside.ge ⟨hKC x₀ hx₀K hx, hx0⟩
    filter_upwards [hWA x ⟨hx, hx0⟩, hnear x hx, hU.mem_nhds (hQU hxQ)] with y hyA hyn hyU hy0
    by_cases hyK : y ∈ K
    · exact iff_of_true (hKW ⟨hyK, hy0⟩) (by simp [him0 y hyK])
    · refine (hyA (hloc y hyU hy0) fun h => hyK h.1).trans
        ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h fun h0 => hyK (hyn.2 ?_)⟩
      exact (mul_eq_zero.1 h0.symm).resolve_left fun h => by simp [h] at hss
  · by_cases hxQ : x ∈ Q.side
    · filter_upwards [hWloc x hxQ fun h => hxn h.1, hU.mem_nhds (hQU hxQ)] with y hy hyU hy0
      exact hy (hloc y hyU hy0)
    · filter_upwards [hWc.isOpen_compl.mem_nhds fun h => hxQ (hWs h)] with y hy _
      exact iff_of_false hy fun h => hxQ (hWs h)

end Frame.IsTransversal

end Canon.Sutured

end
