import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Graph
import Canon.Other.Proofs.Lemmas.Topology.BandMerge
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConnectedHole

/-!
# A disc and arcs that cut a surface into a plane

A connected closed surface has a closed disc and finitely many disjoint arcs outside it, running
transversally between points of its circle, the complement of which is simply connected: a circle
round the vertices of a segment graph gives arcs with simply connected regions, and an arc between
two different regions may be left out.

## Main definitions

* `Canon.DiscArcs`

## Main results

* `Canon.nonempty_discArcs`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A closed disc of an embedded plane and disjoint arcs of segments outside it, with ends
transversal on its circle, that cut the surface into a simply connected region. -/
structure DiscArcs (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] where
  /-- The plane. -/
  plane : ℂ → X
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ plane
  injective_plane : Injective plane
  /-- The radius of the disc. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The segment of an arc. -/
  segment : Fin numArcs → ChartSegment X
  /-- The parameters of the ends, `false` for the start. -/
  endTime : Fin numArcs → Bool → ℝ
  endTime_lt : ∀ q, endTime q false < endTime q true
  outside : ∀ q, ∀ t ∈ Ioo (endTime q false) (endTime q true),
    (segment q).point t ∉ plane '' closedBall 0 radius
  end_mem : ∀ q b, (segment q).point (endTime q b) ∈ plane '' sphere 0 radius
  deriv_start : ∀ q,
    0 < deriv (fun t => ‖invFun plane ((segment q).point t)‖ ^ 2) (endTime q false)
  deriv_end : ∀ q,
    deriv (fun t => ‖invFun plane ((segment q).point t)‖ ^ 2) (endTime q true) < 0
  arcs_disjoint : Pairwise fun q q' => Disjoint
    ((segment q).point '' Icc (endTime q false) (endTime q true))
    ((segment q').point '' Icc (endTime q' false) (endTime q' true))
  isSimplyConnected : IsSimplyConnected (plane '' closedBall 0 radius ∪
    ⋃ q, (segment q).point '' Icc (endTime q false) (endTime q true))ᶜ

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- An open part of a segment inside an open set has there an open band about it in which it
separates two path connected halves. -/
private theorem exists_arcBand (σ : ChartSegment X) {a b : ℝ} (hab : a < b) {O : Set X}
    (hO : IsOpen O) (hσ : σ.point '' Ioo a b ⊆ O) :
    ∃ B B₁ B₂ : Set X, IsOpen B ∧ B ⊆ O ∧ IsSimplyConnected B ∧ IsPathConnected B₁ ∧
      IsPathConnected B₂ ∧ σ.point '' Ioo a b ⊆ B ∧
      B \ σ.point '' Ioo a b = B₁ ∪ B₂ := by
  set L : ℝ → ℝ := fun τ => a + (b - a) * τ
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hL : ∀ τ ∈ Ioo (0 : ℝ) 1, L τ ∈ Ioo a b := fun τ hτ => by
    have h1 := mul_pos (sub_pos.2 hab) hτ.1
    have h2 := mul_pos (sub_pos.2 hab) (sub_pos.2 hτ.2)
    constructor <;> simp only [L] <;> nlinarith
  let lift : ℝ × ℝ → ℝ × ℝ := fun p => (L p.1, p.2)
  obtain ⟨w, hw, hwΩ⟩ := exists_edgeWidth
    (Ω := (fun p => σ.tube (lift p)) ⁻¹' O)
    (hO.preimage (σ.isLocalDiffeomorph_tube.contMDiff.continuous.comp (by fun_prop)))
    fun τ hτ => by
      show σ.tube (L τ, 0) ∈ O
      rw [σ.tube_zero]
      exact hσ (mem_image_of_mem _ (hL τ hτ))
  set box : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
  let P : box → X := fun p => σ.tube (L p.1.1, p.1.2 * w p.1.1)
  have hwc : ContinuousOn w (Ioo 0 1) := hw.continuousOn
  have hshear : IsOpenEmbedding fun p : box => (L p.1.1, p.1.2 * w p.1.1) := by
    let S : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
      { toFun := fun p => (L p.1, p.2 * w p.1)
        invFun := fun q => ((q.1 - a) / (b - a), q.2 / w ((q.1 - a) / (b - a)))
        source := box
        target := {q | (q.1 - a) / (b - a) ∈ Ioo (0 : ℝ) 1 ∧
          |q.2| < w ((q.1 - a) / (b - a))}
        map_source' := fun p hp => by
          have h1 : (L p.1 - a) / (b - a) = p.1 := by simp only [L]; field_simp; ring
          have hpos := (hwΩ p.1 hp.1).1
          show (L p.1 - a) / (b - a) ∈ _ ∧ |p.2 * w p.1| < w ((L p.1 - a) / (b - a))
          rw [h1, abs_mul, abs_of_pos hpos]
          exact ⟨hp.1, mul_lt_of_lt_one_left hpos (abs_lt.2 hp.2)⟩
        map_target' := fun q hq => by
          refine ⟨hq.1, abs_lt.1 ?_⟩
          have hpos := (hwΩ _ hq.1).1
          rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
          exact hq.2
        left_inv' := fun p hp => by
          have h1 : (L p.1 - a) / (b - a) = p.1 := by simp only [L]; field_simp; ring
          show ((L p.1 - a) / (b - a), p.2 * w p.1 / w ((L p.1 - a) / (b - a))) = p
          rw [h1, mul_div_cancel_right₀ _ (hwΩ p.1 hp.1).1.ne']
        right_inv' := fun q hq => by
          show (L ((q.1 - a) / (b - a)), q.2 / w ((q.1 - a) / (b - a)) * w ((q.1 - a) / (b - a))) = q
          rw [div_mul_cancel₀ _ (hwΩ _ hq.1).1.ne']
          exact Prod.ext (by simp only [L]; field_simp; ring) rfl
        open_source := isOpen_Ioo.prod isOpen_Ioo
        open_target := by
          have h1 : IsOpen {q : ℝ × ℝ | (q.1 - a) / (b - a) ∈ Ioo (0 : ℝ) 1} :=
            isOpen_Ioo.preimage (by fun_prop)
          have h2 : ContinuousOn (fun q : ℝ × ℝ => |q.2| - w ((q.1 - a) / (b - a)))
              {q | (q.1 - a) / (b - a) ∈ Ioo (0 : ℝ) 1} :=
            continuousOn_snd.abs.sub (hwc.comp (by fun_prop) fun q hq => hq)
          convert h2.isOpen_inter_preimage h1 (isOpen_Iio (a := 0)) using 1
          ext q
          simp
        continuousOn_toFun := ContinuousOn.prodMk (by fun_prop)
          (continuousOn_snd.mul (hwc.comp continuousOn_fst fun p hp => hp.1))
        continuousOn_invFun := ContinuousOn.prodMk (by fun_prop)
          (continuousOn_snd.div (hwc.comp (by fun_prop) fun q hq => hq.1)
            fun q hq => (hwΩ _ hq.1).1.ne') }
    exact S.isOpenEmbedding_restrict
  have hP : IsOpenEmbedding P :=
    (σ.isLocalDiffeomorph_tube.isLocalHomeomorph.isOpenEmbedding_of_injective
      σ.injective_tube).comp hshear
  have himage : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S → S.Nonempty → S ⊆ box →
      IsSimplyConnected (P '' (Subtype.val ⁻¹' S)) := fun {S} hS hne hsub => by
    rw [hP.isEmbedding.isSimplyConnected_image,
      ← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
    have := hS.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace S)
  have hzero : ∀ p : box, P p ∈ σ.point '' Ioo a b ↔ p.1.2 = 0 := fun p => by
    constructor
    · rintro ⟨t, -, h⟩
      rw [← σ.tube_zero] at h
      have := (congrArg Prod.snd (σ.injective_tube h)).symm
      exact (mul_eq_zero.1 this).resolve_right (hwΩ _ p.2.1).1.ne'
    · intro h
      refine ⟨L p.1.1, hL _ p.2.1, ?_⟩
      show σ.point (L p.1.1) = σ.tube (L p.1.1, p.1.2 * w p.1.1)
      rw [h, zero_mul, σ.tube_zero]
  have hbox : P '' (Subtype.val ⁻¹' box) = range P := by
    rw [show (Subtype.val ⁻¹' box : Set box) = univ from eq_univ_of_forall fun p => p.2, image_univ]
  refine ⟨range P, P '' (Subtype.val ⁻¹' (Ioo 0 1 ×ˢ Ioo (0 : ℝ) 1)),
    P '' (Subtype.val ⁻¹' (Ioo 0 1 ×ˢ Ioo (-1 : ℝ) 0)), hP.isOpen_range, ?_,
    hbox ▸ himage ((convex_Ioo 0 1).prod (convex_Ioo (-1) 1)) ?_ subset_rfl,
    (himage ((convex_Ioo 0 1).prod (convex_Ioo 0 1)) ?_ ?_).isPathConnected,
    (himage ((convex_Ioo 0 1).prod (convex_Ioo (-1) 0)) ?_ ?_).isPathConnected, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    show σ.tube (lift (p.1.1, p.1.2 * w p.1.1)) ∈ O
    refine (hwΩ _ p.2.1).2.2 _ ?_
    rw [abs_mul, abs_of_pos (hwΩ _ p.2.1).1]
    exact mul_le_of_le_one_left (hwΩ _ p.2.1).1.le (abs_le.2 ⟨p.2.2.1.le, p.2.2.2.le⟩)
  · exact ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · exact Set.prod_mono subset_rfl (Ioo_subset_Ioo (by norm_num) le_rfl)
  · exact ⟨(1 / 2, -(1 / 2)), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · exact Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (by norm_num))
  · rintro _ ⟨t, ht, rfl⟩
    have hτ : (t - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.2 ht.1) (sub_pos.2 hab),
        (div_lt_one (sub_pos.2 hab)).2 (by linarith [ht.2])⟩
    refine ⟨⟨((t - a) / (b - a), 0), hτ, by norm_num⟩, ?_⟩
    show σ.tube (a + (b - a) * ((t - a) / (b - a)), 0 * _) = _
    rw [mul_div_cancel₀ _ hba, zero_mul, add_sub_cancel, σ.tube_zero]
  · ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hy⟩
      rcases lt_or_gt_of_ne (fun h => hy ((hzero p).2 h)) with h | h
      · exact .inr ⟨p, ⟨p.2.1, p.2.2.1, h⟩, rfl⟩
      · exact .inl ⟨p, ⟨p.2.1, h, p.2.2.2⟩, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨mem_range_self p, fun h => hp.2.1.ne' ((hzero p).1 h)⟩
      · exact ⟨mem_range_self p, fun h => hp.2.2.ne ((hzero p).1 h)⟩

/-- A connected closed surface has a disc and arcs that cut it into a simply connected region. -/
theorem nonempty_discArcs [CompactSpace X] [ConnectedSpace X] : Nonempty (DiscArcs X) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨G, E, hG, -⟩ := exists_isSegmentGraph (X := X) finite_empty
  obtain ⟨c⟩ := exists_circleCut hG.finite (fun s hs t ht hne =>
    hG.finite_vertices.subset (hG.inter_subset s hs t ht hne)) hG.finite_vertices
  set D := c.plane
  set r := ‖c.base‖
  have hr : 0 < r := norm_pos_iff.2 c.base_ne_zero
  have hDc : Continuous D := c.isLocalDiffeomorph.contMDiff.continuous
  have hDo : IsOpenEmbedding D :=
    c.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective c.injective_plane
  set M := D '' closedBall (0 : ℂ) r
  set arc : Fin c.numArcs → Set X := fun q =>
    (c.segment q).point '' Icc (c.endTime q false) (c.endTime q true)
  set inner : Fin c.numArcs → Set X := fun q =>
    (c.segment q).point '' Ioo (c.endTime q false) (c.endTime q true)
  have hMc : IsCompact M := (isCompact_closedBall _ _).image hDc
  have harc : ∀ q, IsClosed (arc q) := fun q =>
    (isCompact_Icc.image (c.segment q).contMDiff_point.continuous).isClosed
  let U : Finset (Fin c.numArcs) → Set X := fun s => (M ∪ ⋃ q ∈ s, arc q)ᶜ
  have hU : ∀ s, IsOpen (U s) := fun s =>
    (hMc.isClosed.union (isClosed_biUnion_finset fun q _ => harc q)).isOpen_compl
  have hends : ∀ q, arc q ⊆ inner q ∪ M := fun q => by
    rintro _ ⟨t, ht, rfl⟩
    have hend : ∀ b, (c.segment q).point (c.endTime q b) ∈ M := fun b =>
      ⟨c.endPoint q b, mem_closedBall_zero_iff.2 (c.norm_endPoint q b).le, c.plane_endPoint q b⟩
    rcases ht.1.eq_or_lt with h | h
    · exact .inr (h ▸ hend false)
    rcases ht.2.eq_or_lt with h' | h'
    · exact .inr (h'.symm ▸ hend true)
    · exact .inl (mem_image_of_mem _ ⟨h, h'⟩)
  -- all arcs leave simply connected regions
  have hcar : ChartSegment.carriers G ⊆ M ∪ ⋃ q ∈ (Finset.univ : Finset _), arc q := fun y hy =>
    (c.covers hy).imp (fun h => image_mono ball_subset_closedBall h) fun h => by simpa [arc] using h
  have hall : ∀ x ∈ U Finset.univ, IsSimplyConnected (connectedComponentIn (U Finset.univ) x) := by
    intro x hx
    have hxG : x ∉ ChartSegment.carriers G := fun h => hx (hcar h)
    obtain ⟨C, hC, hxC, hC', hCd, hCc⟩ := hG.exists_plane x hxG
    have hCsub : connectedComponentIn (U Finset.univ) x ⊆ C \ M := fun y hy =>
      ⟨isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hC
        ⟨x, mem_connectedComponentIn hx, hxC⟩ (fun z hz => by_contra fun hzC =>
          connectedComponentIn_subset _ _ hz.2 (hcar (hCc ⟨hz.1, hzC⟩))) hy,
        fun h => connectedComponentIn_subset _ _ hy (.inl h)⟩
    have hdiff : C \ M ⊆ U Finset.univ := by
      rintro y ⟨hy, hyM⟩ (h | h)
      · exact hyM h
      · obtain ⟨q, -, t, ht, rfl⟩ := mem_iUnion₂.1 h
        refine disjoint_left.1 hCd hy (ChartSegment.carrier_subset_carriers (c.segment_mem q) ?_)
        exact mem_image_of_mem _
          ⟨(c.endTime_mem q false).1.trans ht.1, ht.2.trans (c.endTime_mem q true).2⟩
    rw [show connectedComponentIn (U Finset.univ) x = connectedComponentIn (C \ M) x from
      Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hCsub) (connectedComponentIn_mono x hdiff)]
    refine isSimplyConnected_component_diff hC hC' hMc
      ((convex_closedBall (0 : ℂ) r).isPreconnected.image D hDc.continuousOn) (fun hMC => ?_)
      ⟨hxC, fun h => hx (.inl h)⟩
    obtain ⟨v, hv⟩ := hG.nonempty_vertices
    exact disjoint_left.1 hCd (hMC (image_mono ball_subset_closedBall (c.subset_ball hv)))
      (hG.subset_carriers hv)
  -- the complement of the disc is connected
  have hMpre : IsPreconnected Mᶜ := by
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hM' : M = (D ∘ L) '' closedBall 0 r := by
      rw [image_comp, L.image_closedBall, map_zero]
    rw [hM']
    exact isPreconnected_compl_image_closedBall (hDo.comp L.toHomeomorph.isOpenEmbedding) hr.le
  have hUne : ∀ s, (U s).Nonempty := fun s => by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D ((1 + ε : ℝ) • c.base) ∉ ChartSegment.carriers G := by
      have hfc : Continuous fun ε : ℝ => D ((1 + ε) • c.base) := hDc.comp (by fun_prop)
      refine nhdsWithin_le_nhds (((ChartSegment.isCompact_carriers
        hG.finite).isClosed.isOpen_compl.preimage hfc).mem_nhds ?_)
      simpa using c.base_notMem
    obtain ⟨ε, hεG, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨D ((1 + ε) • c.base), fun h => ?_⟩
    rcases h with ⟨z, hz, hzx⟩ | h
    · rw [c.injective_plane hzx, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs] at hz
      have : (1 : ℝ) < |1 + ε| := lt_of_lt_of_le (by linarith [show (0:ℝ) < ε from hε]) (le_abs_self _)
      nlinarith
    · obtain ⟨q, -, t, ht, hq⟩ := mem_iUnion₂.1 h
      exact hεG (hq ▸ ChartSegment.carrier_subset_carriers (c.segment_mem q) (mem_image_of_mem _
        ⟨(c.endTime_mem q false).1.trans ht.1, ht.2.trans (c.endTime_mem q true).2⟩))
  -- leave out arcs until one region is left
  suffices key : ∀ s : Finset (Fin c.numArcs),
      (∀ x ∈ U s, IsSimplyConnected (connectedComponentIn (U s) x)) →
      ∃ s', IsSimplyConnected (U s') by
    obtain ⟨s, hs⟩ := key _ hall
    let f := s.equivFin.symm
    exact ⟨{
      plane := D
      isLocalDiffeomorph := c.isLocalDiffeomorph
      injective_plane := c.injective_plane
      radius := r
      radius_pos := hr
      numArcs := s.card
      segment := fun q => c.segment (f q)
      endTime := fun q => c.endTime (f q)
      endTime_lt := fun q => c.endTime_lt _
      outside := fun q => c.outside _
      end_mem := fun q b =>
        ⟨_, mem_sphere_zero_iff_norm.2 (c.norm_endPoint _ b), c.plane_endPoint _ b⟩
      deriv_start := fun q => c.deriv_start _
      deriv_end := fun q => c.deriv_end _
      arcs_disjoint := fun q q' hne => c.arcs_disjoint fun h =>
        hne (f.injective (Subtype.ext h))
      isSimplyConnected := by
        have : (⋃ q : Fin s.card, arc (f q)) = ⋃ q ∈ s, arc q := by
          ext y
          simp only [mem_iUnion, exists_prop]
          exact ⟨fun ⟨q, hq⟩ => ⟨_, (f q).2, hq⟩,
            fun ⟨q, hqs, hq⟩ => ⟨f.symm ⟨q, hqs⟩, by rwa [f.apply_symm_apply]⟩⟩
        show IsSimplyConnected (M ∪ ⋃ q, arc (f q))ᶜ
        rw [this]
        exact hs }⟩
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro hsc
  by_cases hpre : IsPreconnected (U s)
  · obtain ⟨x, hx⟩ := hUne s
    exact ⟨s, hpre.connectedComponentIn hx ▸ hsc x hx⟩
  -- the bands
  have hdisj : ∀ q ∈ s, inner q ⊆ (M ∪ ⋃ q' ∈ s.erase q, arc q')ᶜ := fun q _ => by
    rintro _ ⟨t, ht, rfl⟩ (h | h)
    · exact c.outside q t ht h
    · obtain ⟨q', hq', h⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (c.arcs_disjoint (Finset.ne_of_mem_erase hq').symm)
        (mem_image_of_mem _ (Ioo_subset_Icc_self ht)) h
  choose B B₁ B₂ hBo hBO hBs hB₁ hB₂ hBi hBd using fun q : s =>
    exists_arcBand (c.segment q) (c.endTime_lt q) (O := U (s.erase q)) (hU _) (hdisj q q.2)
  have hBU : ∀ q : s, B q ∩ U s = B₁ q ∪ B₂ q := fun q => by
    rw [← hBd q]
    ext y
    constructor
    · exact fun ⟨hy, hyU⟩ => ⟨hy, fun h => hyU (.inr (mem_iUnion₂.2 ⟨q, q.2,
        image_mono Ioo_subset_Icc_self h⟩))⟩
    · rintro ⟨hy, hyi⟩
      refine ⟨hy, fun h => ?_⟩
      rcases h with h | h
      · exact hBO q hy (.inl h)
      · obtain ⟨q', hq', h⟩ := mem_iUnion₂.1 h
        by_cases hqq : q' = q
        · subst hqq
          rcases hends _ h with h | h
          exacts [hyi h, hBO q hy (.inl h)]
        · exact hBO q hy (.inr (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨hqq, hq'⟩, h⟩))
  choose w₁ hw₁ using fun q => (hB₁ q).nonempty
  choose w₂ hw₂ using fun q => (hB₂ q).nonempty
  obtain ⟨q, hq⟩ : ∃ q : s,
      connectedComponentIn (U s) (w₁ q) ≠ connectedComponentIn (U s) (w₂ q) := by
    by_contra! hsame
    refine hpre (isPreconnected_of_bands (hU s) hBo (fun i j hij => ?_)
      (fun q => (hBU q).superset (.inl (hw₁ q))) (fun q => ?_) ?_)
    · refine disjoint_left.2 fun y ⟨hy, hyU⟩ hyj => ?_
      rcases not_not.1 hyU with h | h
      · exact hBO i hy (.inl h)
      · obtain ⟨q', hq', h⟩ := mem_iUnion₂.1 h
        by_cases hqi : q' = i
        · exact hBO j hyj (.inr (mem_iUnion₂.2 ⟨q',
            Finset.mem_erase.2 ⟨fun e => hij (Subtype.ext (hqi.symm.trans e)), hq'⟩, h⟩))
        · exact hBO i hy (.inr (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨hqi, hq'⟩, h⟩))
    · rw [hBU q]
      refine union_subset ((hB₁ q).isConnected.isPreconnected.subset_connectedComponentIn (hw₁ q)
        fun y hy => ((hBU q).superset (.inl hy)).2) ?_
      rw [hsame q]
      exact (hB₂ q).isConnected.isPreconnected.subset_connectedComponentIn (hw₂ q)
        fun y hy => ((hBU q).superset (.inr hy)).2
    · convert hMpre using 1
      ext y
      constructor
      · rintro (h | h) hyM
        · exact h (.inl hyM)
        · obtain ⟨q, hq⟩ := mem_iUnion.1 h
          exact hBO q hq (.inl hyM)
      · intro hyM
        by_cases h : y ∈ U s
        · exact .inl h
        · obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 ((not_not.1 h).resolve_left hyM)
          exact .inr (mem_iUnion.2 ⟨⟨q, hq⟩, hBi _ ((hends q hy).resolve_right hyM)⟩)
  refine ih (s.erase q) (Finset.erase_ssubset q.2) fun x hx => ?_
  have hnew : U (s.erase q) = U s ∪ B q := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset (fun y hy h => hy (h.imp id fun h' =>
      biUnion_subset_biUnion_left (Finset.erase_subset _ s) h')) (hBO q))
    by_cases h : y ∈ U s
    · exact .inl h
    · obtain ⟨q', hq', hyq⟩ := mem_iUnion₂.1 ((not_not.1 h).resolve_left fun hM => hy (.inl hM))
      have hqq : q' = q := by_contra fun hne =>
        hy (.inr (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨hne, hq'⟩, hyq⟩))
      subst hqq
      exact .inr (hBi q ((hends _ hyq).resolve_right fun hM => hy (.inl hM)))
  rw [hnew] at hx ⊢
  exact isSimplyConnected_component_union_band (hU s) (hBo q) (hBU q) (hBs q) (hB₁ q) (hB₂ q)
    (hw₁ q) (hw₂ q) hq hsc hx

end Canon

end
