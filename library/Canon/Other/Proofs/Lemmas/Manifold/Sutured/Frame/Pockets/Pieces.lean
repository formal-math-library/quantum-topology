import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRims
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Components
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutDiscs
import Canon.Other.Proofs.Lemmas.Topology.SuperlevelPush

/-!
# The open pieces of the discs of a frame

The open pieces are the components of the discs less their edge and the sheet. At small widths each
gives one piece of the cut, and each component of the open cut one child. If at arbitrarily small
widths some piece that reaches no core has fewer than two crossings, some open piece that reaches
no core has, at arbitrarily small widths, a rim without new sutures.

## Main definitions

* `Canon.Sutured.Piece.openCut`, `Canon.Sutured.Frame.openPiece`

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_piece_eq`
* `Canon.Sutured.Frame.IsTransversal.finite_pieces`
* `Canon.Sutured.Frame.IsTransversal.eventually_exists_rim`
* `Canon.Sutured.Frame.IsTransversal.eventually_disjoint_openPiece`
* `Canon.Sutured.Frame.IsTransversal.exists_free_piece_mem`
* `Canon.Sutured.Frame.IsTransversal.exists_free_piece`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- The points of the piece off the edge and the sheet. -/
def Piece.openCut (P : Piece N) (φ : N → ℂ) : Set N :=
  {y | 0 < Piece.cutGauge φ y * P.height y}

namespace Piece

theorem pos_of_mem_openCut {y : N} (hy : y ∈ P.openCut φ) : 0 < P.height y :=
  pos_of_mul_pos_right hy (Complex.normSq_nonneg _)

theorem ne_one_of_mem_openCut {y : N} (hy : y ∈ P.openCut φ) : φ y ≠ 1 := fun h => by
  simp [openCut, cutGauge, h] at hy

theorem mem_openCut {y : N} (h : 0 < P.height y) (h1 : φ y ≠ 1) : y ∈ P.openCut φ :=
  mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 h1)) h

theorem isOpen_openCut (hφ : Continuous φ) : IsOpen (P.openCut φ) :=
  isOpen_lt continuous_const
    ((Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul P.continuous_height)

/-- The cut of a positive width lies in the open cut. -/
theorem mem_openCut_of_cutHeight {δ : ℝ} (hδ : 0 < δ) {y : N} (hy : 0 ≤ P.cutHeight φ δ y) :
    y ∈ P.openCut φ :=
  show 0 < Piece.cutGauge φ y * P.height y from hδ.trans_le (sub_nonneg.1 hy)

/-- Each point of the open cut lies in the cuts of small width. -/
theorem eventually_cutHeight_nonneg {y : N} (hy : y ∈ P.openCut φ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ P.cutHeight φ δ y :=
  nhdsWithin_le_nhds ((eventually_le_nhds hy).mono fun _ h => sub_nonneg.2 h)

end Piece

/-- The component of a point in the discs less the edge and the sheet. -/
def Frame.openPiece (F : Frame O P) (φ : N → ℂ) (z : N) : Set N :=
  connectedComponentIn (discSet P F.core F.disc ∩ P.openCut φ) z

namespace Frame

theorem openPiece_subset (F : Frame O P) (φ : N → ℂ) (z : N) :
    F.openPiece φ z ⊆ discSet P F.core F.disc ∩ P.openCut φ :=
  connectedComponentIn_subset _ _

theorem mem_openPiece {F : Frame O P} {z : N}
    (hz : z ∈ discSet P F.core F.disc ∩ P.openCut φ) : z ∈ F.openPiece φ z :=
  mem_connectedComponentIn hz

theorem isPreconnected_openPiece (F : Frame O P) (φ : N → ℂ) (z : N) :
    IsPreconnected (F.openPiece φ z) :=
  isPreconnected_connectedComponentIn

theorem openPiece_eq {F : Frame O P} {x z : N} (hx : x ∈ F.openPiece φ z) :
    F.openPiece φ x = F.openPiece φ z :=
  (connectedComponentIn_eq hx).symm

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] {F : Frame O P}

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- An open piece is closed in the open cut. -/
theorem closure_openPiece_inter {z : N} :
    closure (F.openPiece φ z) ∩ P.openCut φ ⊆ F.openPiece φ z := by
  rintro x ⟨hx, hxU⟩
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hx
  rw [← openPiece_eq hw]
  exact ((F.isPreconnected_openPiece φ z).subset_closure (subset_insert x _)
    (insert_subset hx subset_closure)).subset_connectedComponentIn (mem_insert_of_mem x hw)
    (insert_subset (show x ∈ discSet P F.core F.disc ∩ P.openCut φ from ⟨hxS, hxU⟩)
      (F.openPiece_subset φ z)) (mem_insert x _)

omit [T2Space N] [SigmaCompactSpace N] in
/-- Near a point of an open piece off the cores the piece is where `Im disc` vanishes. -/
theorem eventually_mem_openPiece (hφ : Continuous φ) {x z : N} (hx : x ∈ F.openPiece φ z)
    (hfree : ∀ i, Disjoint (F.openPiece φ z) {y | F.core i y = 0}) :
    ∀ᶠ y in 𝓝 x, y ∈ P.openCut φ ∧ ((F.disc y).im = 0 → y ∈ F.openPiece φ z) := by
  obtain ⟨hxS, hxU⟩ := F.openPiece_subset φ z hx
  obtain ⟨W, hW, hxW, hWU, hpre, -⟩ := F.exists_disc_box hxS
    (inter_mem ((Piece.isOpen_openCut hφ).mem_nhds hxU) (F.eventually_mem_discSet_iff hxS))
  filter_upwards [hW.mem_nhds hxW] with y hy
  refine ⟨(hWU hy).1, fun him => ?_⟩
  have hyS : y ∈ discSet P F.core F.disc :=
    (hWU hy).2.2 ⟨(Piece.pos_of_mem_openCut (hWU hy).1).le,
      fun i hi => absurd hi fun h => disjoint_left.1 (hfree i) hx h, him⟩
  rw [← openPiece_eq hx]
  have hsub : W ∩ discSet P F.core F.disc ⊆ discSet P F.core F.disc ∩ P.openCut φ :=
    fun v hv => ⟨hv.2, (hWU hv.1).1⟩
  exact hpre.subset_connectedComponentIn ⟨hxW, hxS⟩ hsub ⟨hy, hyS⟩

/-- The open pieces of the discs are path connected. -/
theorem isPathConnected_piece (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ discSet P F.core F.disc ∩ P.openCut φ) :
    IsPathConnected (F.openPiece φ x) := by
  have := (isTopologicalManifoldWithBoundary_discSet F).1.locallyPathConnectedSpace
  let V : Set (discSet P F.core F.disc) := (↑) ⁻¹' P.openCut φ
  have hV : IsOpen V :=
    (Piece.isOpen_openCut hφ.contMDiff.continuous).preimage continuous_subtype_val
  have himage : F.openPiece φ x =
      (↑) '' connectedComponentIn V ⟨x, hx.1⟩ := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · have hs := connectedComponentIn_subset (discSet P F.core F.disc ∩ P.openCut φ) x
      have hpre : IsPreconnected ((↑) ⁻¹' connectedComponentIn
          (discSet P F.core F.disc ∩ P.openCut φ) x : Set (discSet P F.core F.disc)) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 (hs.trans inter_subset_left)]
        exact isPreconnected_connectedComponentIn
      exact ⟨⟨y, (hs hy).1⟩, hpre.subset_connectedComponentIn
        (show (⟨x, hx.1⟩ : discSet P F.core F.disc).1 ∈ connectedComponentIn
          (discSet P F.core F.disc ∩ P.openCut φ) x from mem_connectedComponentIn hx)
        (fun z hz => (hs hz).2) hy, rfl⟩
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem (Subtype.val : discSet P F.core F.disc → N)
          (mem_connectedComponentIn (show (⟨x, hx.1⟩ : discSet P F.core F.disc) ∈ V from hx.2))) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.2, (connectedComponentIn_subset V _ hz :)⟩
  rw [himage]
  exact (hV.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (show _ ∈ V from hx.2))).image continuous_subtype_val

end Frame

namespace Frame.IsTransversal

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {F : Frame O P} (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

/-- At small widths a component of the cut is the part of a component of the open cut in it. -/
theorem eventually_component_eq :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, 0 ≤ P.cutHeight φ δ x →
      connectedComponentIn {y | 0 ≤ P.cutHeight φ δ y} x =
        connectedComponentIn (P.openCut φ) x ∩ {y | 0 ≤ P.cutHeight φ δ y} := by
  obtain ⟨η, hη, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioc_mem_nhdsGT hη] with δ hδ x hx
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
  have hcut : {y | 0 ≤ P.cutHeight φ δ y} = P.side ∩ {y | δ ≤ u y} := by
    ext y
    exact ⟨fun h => ⟨(Piece.pos_of_mem_openCut (Piece.mem_openCut_of_cutHeight hδ.1 h)).le,
      sub_nonneg.1 (show 0 ≤ P.cutHeight φ δ y from h)⟩,
      fun h => show 0 ≤ P.cutHeight φ δ y from sub_nonneg.2 h.2⟩
  have hopen : P.openCut φ = P.side ∩ {y | 0 < u y} := by
    ext y
    exact ⟨fun h => ⟨(Piece.pos_of_mem_openCut h).le, h⟩, fun h => h.2⟩
  have hpath : IsPathConnected (connectedComponentIn (P.openCut φ) x) := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
    exact ((Piece.isOpen_openCut hφ.contMDiff.continuous).connectedComponentIn
      ).isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2
        (Piece.mem_openCut_of_cutHeight hδ.1 hx))
  have hx' : x ∈ P.side ∩ {y | δ ≤ u y} := hcut.subset hx
  rw [hopen] at hpath
  rw [hcut, hopen]
  refine (connectedComponentIn_inter_le_of_push hu.continuous hδ.1 (fun a ha => ?_) ?_ hpath).trans
    ?_
  · refine (exists_band_deformation
      (σ := fun i : Empty => i.elim) (Z := fun i : Empty => i.elim) (J := ∅) (K := P.side)
      (b := δ) hu (fun i => i.elim)
      (P.isCompact_side.inter_right (isClosed_Icc.preimage hu.continuous))
      (fun i => i.elim) (fun y hy c v => ?_) (fun i => i.elim) (fun y _ j hj => j.elim)
      (fun y hy => ?_) (fun i => i.elim) ha.2).elim fun H ⟨hH, _, hfix, hmove, _⟩ =>
        ⟨fun y => H (1, y), hH.comp (continuous_const.prodMk continuous_id),
          fun y hy => hfix y hy 1, fun y hy hay =>
            ⟨((hmove y hy hay).2 1 ⟨zero_le_one, le_rfl⟩).1, (hmove y hy hay).1⟩⟩
    · obtain ⟨w, hw⟩ := exists_mfderiv_single
        (hreg y hy.1 (ha.1.trans_le hy.2.1) (hy.2.2.trans hδ.2)).1 c
      exact ⟨w, hw, fun i => i.elim⟩
    · filter_upwards [(isOpen_lt continuous_const P.continuous_height).mem_nhds
        (show 0 < P.height y from Piece.pos_of_mem_openCut (φ := φ) (ha.1.trans_le hy.2.1))]
        with z hz _ _ _
      exact le_of_lt hz
  · exact hx'
  · rw [inter_comm P.side {y | δ ≤ u y}, ← inter_assoc]
    exact (inter_eq_left.2 fun y hy => (connectedComponentIn_subset _ _ hy.1).1).symm

/-- At small widths a piece of the cut of the discs is the part of an open piece in the cut. -/
theorem eventually_piece_eq :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x =
        F.openPiece φ x ∩
          {y | 0 ≤ P.cutHeight φ δ y} := by
  filter_upwards [hpos.eventually_deformation_offCores hφ, self_mem_nhdsWithin]
    with δ hdef (hδ : 0 < δ) x hx
  have hcut : ∀ y, 0 ≤ P.cutHeight φ δ y ↔ δ ≤ Piece.cutGauge φ y * P.height y :=
    fun y => sub_nonneg
  simp only [hcut] at hx ⊢
  refine connectedComponentIn_inter_le_of_push
    ((Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height) hδ
    (fun a ha => ?_) hx (Frame.isPathConnected_piece hφ
      ⟨hx.1, Piece.mem_openCut_of_cutHeight hδ ((hcut x).2 hx.2)⟩)
  obtain ⟨H, hH, -, hfix, hmove⟩ := hdef a ha.1 δ ha.2 le_rfl
  exact ⟨fun y => H (1, y), hH.comp (continuous_const.prodMk continuous_id),
    fun y hy => hfix y hy 1, fun y hy hay => ⟨((hmove y hy.1 hay).2 1 ⟨zero_le_one, le_rfl⟩).2.2.1.2
      hy, (hmove y hy.1 hay).1⟩⟩

omit [SigmaCompactSpace N] in
/-- The discs fall into finitely many open pieces. -/
theorem finite_pieces :
    (connectedComponentIn (discSet P F.core F.disc ∩ P.openCut φ) ''
      (discSet P F.core F.disc ∩ P.openCut φ)).Finite := by
  classical
  set T := discSet P F.core F.disc ∩ P.openCut φ
  suffices h : ∀ D ∈ F.discs, (connectedComponentIn T '' (D ∩ T)).Finite by
    refine (F.finite_discs.biUnion h).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hx.1, x,
      ⟨mem_connectedComponentIn hx.1, hx⟩, rfl⟩
  intro D hD
  have hDs := F.subset_discSet hD
  set n := (connectedComponentIn (D ∩ φ ⁻¹' {1}) '' (D ∩ φ ⁻¹' {1})).ncard + 1
  by_contra hinf
  obtain ⟨t, hts, htn⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
  have : Nonempty N := let ⟨x, _⟩ := hD; ⟨x⟩
  choose! p hp hpC using fun C (hC : C ∈ t) => hts hC
  obtain ⟨δ, ⟨hfin, hn⟩, hall, hδ⟩ := ((F.eventually_ncard_pieces hφ hD hpos.off_cores
    (fun x hx => hpos.transverse x (hDs hx)) (fun x hx => hpos.transverse_edge x (hDs hx))).and
      (((eventually_all_finite t.finite_toSet).2 fun C hC =>
        Piece.eventually_cutHeight_nonneg (hp C hC).2.2).and self_mem_nhdsWithin)).exists
  set A := D ∩ {y | 0 ≤ P.cutHeight φ δ y}
  have hA : A ⊆ T := fun y hy => ⟨hDs hy.1, Piece.mem_openCut_of_cutHeight hδ hy.2⟩
  have hle : (t : Set (Set N)).ncard ≤ (connectedComponentIn A '' A).ncard := by
    refine ncard_le_ncard_of_injOn (fun C => connectedComponentIn A (p C))
      (fun C hC => mem_image_of_mem _ ⟨(hp C hC).1, hall C hC⟩) (fun C hC C' hC' h => ?_) hfin
    have hm : p C ∈ connectedComponentIn A (p C') :=
      (congrArg (p C ∈ ·) h).mp (mem_connectedComponentIn ⟨(hp C hC).1, hall C hC⟩)
    rw [← hpC C hC, ← hpC C' hC']
    exact (connectedComponentIn_eq (connectedComponentIn_mono _ hA hm)).symm
  rw [ncard_coe_finset, htn, hn] at hle
  omega

/-- At small widths the part in the cut of an open piece off the cores is a disc whose rim is where
it meets the edge of the cut. -/
theorem eventually_exists_rim :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ discSet P F.core F.disc ∩ P.openCut φ,
      (∀ i, Disjoint (F.openPiece φ z)
        {y | F.core i y = 0}) →
      (F.openPiece φ z ∩
        {y | 0 ≤ P.cutHeight φ δ y}).Nonempty →
      ∃ g : ℂ → N, IsDiscMap g ∧
        g '' closedBall 0 1 = F.openPiece φ z ∩
          {y | 0 ≤ P.cutHeight φ δ y} ∧
        g '' sphere 0 1 = F.openPiece φ z ∩
          {y | P.cutHeight φ δ y = 0} := by
  obtain ⟨η, hη, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioc_mem_nhdsGT hη, hpos.eventually_isDisc_pieces hφ,
    hpos.eventually_piece_eq hφ] with δ hδ hdisc heq z hz hfree ⟨x, hxK, hxδ⟩
  set K := F.openPiece φ z
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ δ) := Piece.contMDiff_cutHeight hφ.contMDiff δ
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hu : ∀ w, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) w :=
    fun w => (((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff)
      w).mdifferentiableAt (by simp)
  have hedge : ∀ w ∈ discSet P F.core F.disc, P.cutHeight φ δ w = 0 → _ := fun w hw h0 =>
    hreg w hw.1.1 (show 0 < Piece.cutGauge φ w * P.height w from (sub_eq_zero.1 h0).symm ▸ hδ.1)
      ((sub_eq_zero.1 h0).le.trans hδ.2)
  obtain ⟨hX, hbd⟩ := isTopologicalManifoldWithBoundary_ones_inter
    (fun i => (F.isStage i).isCompactSide.contMDiff)
    F.disjoint F.contMDiff F.norm_eq_one F.regular F.transverse_core hf
    (fun y hy => (Piece.pos_of_mem_openCut (φ := φ) (Piece.mem_openCut_of_cutHeight hδ.1 hy)).le)
    (fun w hw h0 => surjective_mfderiv_shift (f := P.cutHeight φ δ) (c := δ) .rfl (hu w)
      ((ht w).mdifferentiableAt (by simp)) ((hedge w hw h0).2.2.1 hw))
    fun i w hw h0 hi => surjective_mfderiv_shift (f := P.cutHeight φ δ) (c := δ) .rfl (hu w)
      ((((F.isStage i).isCompactSide.contMDiff.prodMk_space ht) w).mdifferentiableAt (by simp))
      ((hedge w hw h0).2.2.2 i hw hi)
  set A := discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}
  have hxA : x ∈ A := ⟨(connectedComponentIn_subset _ _ hxK).1, hxδ⟩
  have hC : K ∩ {y | 0 ≤ P.cutHeight φ δ y} = connectedComponentIn A x := by
    rw [heq x hxA, openPiece_eq hxK]
  obtain ⟨e⟩ := hdisc x hxA
  obtain ⟨g, hg, hgi, hgr⟩ := exists_isDiscMap_of_homeomorph_closedBall e
  refine ⟨g, hg, hgi.trans hC.symm, hgr.trans ?_⟩
  have := hX.locallyPathConnectedSpace
  set Cx := connectedComponent (⟨x, hxA⟩ : A)
  have hopen : IsOpenEmbedding (Subtype.val : Cx → A) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  let ι : Cx ≃ₜ connectedComponentIn A x :=
    (IsEmbedding.subtypeVal.homeomorphImage Cx).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hxA).symm)
  rw [← image_manifoldBoundary ι]
  ext y
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hwA := (mem_manifoldBoundary_iff_of_isOpenEmbedding hopen w).2 hw
    have hmem : (w.1 : N) ∈ K ∩ {y | 0 ≤ P.cutHeight φ δ y} := hC ▸ (ι w).2
    refine ⟨hmem.1, (hbd.le hwA).resolve_right fun ⟨i, hi⟩ => ?_⟩
    exact disjoint_left.1 (hfree i) hmem.1 hi
  · rintro ⟨hyK, hy0⟩
    have hy : y ∈ connectedComponentIn A x := hC ▸ ⟨hyK, hy0.ge⟩
    refine ⟨⟨y, hy⟩, ⟨ι.symm ⟨y, hy⟩, ?_, ι.apply_symm_apply _⟩, rfl⟩
    refine (mem_manifoldBoundary_iff_of_isOpenEmbedding hopen _).1 (hbd.ge (.inl ?_))
    have : ((ι.symm ⟨y, hy⟩).1 : N) = y :=
      congrArg Subtype.val (ι.apply_symm_apply ⟨y, hy⟩)
    rw [this]
    exact hy0

/-- At small widths a piece of the cut that reaches no core lies in an open piece that reaches no
core. -/
theorem eventually_disjoint_openPiece :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      (∀ i, Disjoint (connectedComponentIn
        (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x) {y | F.core i y = 0}) →
      ∀ i, Disjoint (F.openPiece φ x) {y | F.core i y = 0} := by
  set S := discSet P F.core F.disc
  set T := S ∩ P.openCut φ
  have hcore : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C ∈ connectedComponentIn T '' T, ∀ i,
      ¬ Disjoint C {y | F.core i y = 0} →
        ¬ Disjoint (C ∩ {y | 0 ≤ P.cutHeight φ δ y}) {y | F.core i y = 0} := by
    refine (eventually_all_finite (hpos.finite_pieces hφ)).2 fun C hC =>
      eventually_all.2 fun i => ?_
    by_cases hd : Disjoint C {y | F.core i y = 0}
    · exact .of_forall fun δ h => absurd hd h
    obtain ⟨y, hyC, hy⟩ := not_disjoint_iff.1 hd
    obtain ⟨x, -, rfl⟩ := hC
    exact (Piece.eventually_cutHeight_nonneg (connectedComponentIn_subset _ _ hyC).2).mono
      fun δ hδ _ => not_disjoint_iff.2 ⟨y, ⟨hyC, hδ⟩, hy⟩
  filter_upwards [hcore, hpos.eventually_piece_eq hφ, self_mem_nhdsWithin]
    with δ hcore' heq (hδ : 0 < δ) x hx hd i
  refine by_contra fun h => hcore' _ (mem_image_of_mem _
    (show x ∈ T from ⟨hx.1, Piece.mem_openCut_of_cutHeight hδ hx.2⟩)) i h ?_
  exact heq x hx ▸ hd i

/-- If at arbitrarily small widths some piece off the cores at a point of `B` has fewer than two
crossings, some open piece off the cores at a point of `B` has at arbitrarily small widths a rim
that crosses no new suture. -/
theorem exists_free_piece_mem {B : Set N}
    (hfail : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      x ∈ B ∧ (∀ i, Disjoint (connectedComponentIn
        (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x) {y | F.core i y = 0}) ∧
      (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard < 2) :
    ∃ z ∈ discSet P F.core F.disc ∩ P.openCut φ, z ∈ B ∧
      (∀ i, Disjoint (F.openPiece φ z)
        {y | F.core i y = 0}) ∧
      ∃ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ y ∈ F.openPiece φ z,
          P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0 := by
  classical
  set S := discSet P F.core F.disc
  set T := S ∩ P.openCut φ
  have hfinB : (connectedComponentIn T '' (B ∩ T)).Finite :=
    (hpos.finite_pieces hφ).subset (image_mono inter_subset_right)
  have hcross : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D ∈ F.discs,
      (D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).Finite ∧
      ∀ y ∈ D ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0},
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun w => (Piece.cutGauge φ w * P.height w, P.cutSign φ w, (F.disc w).im)) y) := by
    refine (eventually_all_finite F.finite_discs).2 fun D hD => ?_
    have hDs := F.subset_discSet hD
    have h1 := fun x (hx : x ∈ D) => hpos.transverse_edge x (hDs hx)
    have h2 : ∀ x ∈ D ∩ P.sutures, φ x ≠ 1 := fun x hx => hpos.off_sutures x (hDs hx.1) hx.2
    exact ((F.eventually_ncard_crossings hφ hD hpos.off_cores h2 h1).mono fun δ h => h.1).and
      (F.eventually_surjective_crossings hφ hD hpos.off_cores h2 h1)
  -- such a piece has no crossing at all
  have hmain : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C ∈ connectedComponentIn T '' (B ∩ T),
      (∀ i, Disjoint C {y | F.core i y = 0}) ∧
      ∀ y ∈ C, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0 := by
    refine (hfail.and_eventually ((hpos.eventually_piece_eq hφ).and
      ((hpos.eventually_disjoint_openPiece hφ).and (hcross.and
      ((hpos.eventually_exists_rim hφ).and self_mem_nhdsWithin))))).mono ?_
    rintro δ ⟨⟨x, hx, hxB, hd, hlt⟩, heq, hfree', hcross', hrim, (hδ : 0 < δ)⟩
    rw [heq x hx] at hlt
    have hxT : x ∈ T := ⟨hx.1, Piece.mem_openCut_of_cutHeight hδ hx.2⟩
    set C := connectedComponentIn T x
    have hCfree : ∀ i, Disjoint C {y | F.core i y = 0} := hfree' x hx hd
    refine ⟨C, mem_image_of_mem _ ⟨hxB, hxT⟩, hCfree, fun p hp hp0 hps => ?_⟩
    obtain ⟨g, hg, hgi, hgr⟩ := hrim x hxT hCfree ⟨x, mem_connectedComponentIn hxT, hx.2⟩
    set D := connectedComponentIn S x
    obtain ⟨hfin, hsurj⟩ := hcross' D (mem_image_of_mem _ hx.1)
    have hCD : C ⊆ D := connectedComponentIn_mono x inter_subset_left
    have hpr : p ∈ g '' sphere 0 1 := hgr ▸ ⟨hp, hp0⟩
    have hpS : p ∈ S := (connectedComponentIn_subset T x hp).1
    -- the sutures change sign along the rim at a crossing
    have hsign : ∀ s : ℝ, s ≠ 0 → ∃ᶠ y in 𝓝[g '' sphere 0 1] p, 0 < s * P.cutSign φ y := by
      intro s hs
      have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun w => (Piece.cutGauge φ w * P.height w, P.cutSign φ w, (F.disc w).im) :=
        ((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff).prodMk_space
          ((Piece.contMDiff_cutSign hφ.contMDiff).prodMk_space
            (Complex.imCLM.contMDiff.comp F.contMDiff))
      have hpu : Piece.cutGauge φ p * P.height p = δ := sub_eq_zero.1 hp0
      have hpc : (P.openCut φ) ∈ 𝓝 p := (Piece.isOpen_openCut hφ.contMDiff.continuous).mem_nhds
        (connectedComponentIn_subset T x hp).2
      refine frequently_iff.2 fun {U} hU => ?_
      obtain ⟨U', hU', hUU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
      obtain ⟨W, hW, hpW, hWU, himg, -, hbox⟩ := exists_submersion_box hG
        (hsurj p ⟨hCD hp, hp0, hps⟩)
        (inter_mem (inter_mem hU' hpc) (F.eventually_mem_discSet_iff hpS))
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ((δ, s * t, 0) : ℝ × ℝ × ℝ) ∈
          (fun w => (Piece.cutGauge φ w * P.height w, P.cutSign φ w, (F.disc w).im)) '' W := by
        refine ((continuous_const.prodMk ((continuous_const.mul continuous_id).prodMk
          continuous_const)).tendsto' (0 : ℝ) (δ, 0, 0) (by simp)).eventually
          (himg.mem_nhds ⟨p, hpW, ?_⟩)
        simp [hpu, hps, show F.disc p = 1 from hpS.2]
      obtain ⟨t, ⟨y, hyW, hy⟩, ht : 0 < t⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
      simp only [Prod.mk.injEq] at hy
      have hdiscW : ∀ w ∈ W, (F.disc w).im = 0 → w ∈ T := fun w hw him =>
        ⟨((hWU hw).2).2 ⟨(Piece.pos_of_mem_openCut (hWU hw).1.2).le, fun i hi =>
          absurd hi (fun h => disjoint_left.1 (hCfree i) hp h), him⟩, (hWU hw).1.2⟩
      have hyC : y ∈ C := by
        rw [show C = connectedComponentIn T p from connectedComponentIn_eq hp]
        refine (hbox _ ((convex_univ : Convex ℝ (univ : Set ℝ)).prod
          ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_singleton (0 : ℝ))))).1
          |>.subset_connectedComponentIn ⟨hpW, by simp [show F.disc p = 1 from hpS.2]⟩
            (fun w hw => hdiscW w hw.1 hw.2.2.2) ⟨hyW, by simp [hy.2.2]⟩
      refine ⟨y, hUU' ⟨(hWU hyW).1.1, hgr ▸ ⟨hyC, sub_eq_zero.2 hy.1⟩⟩, ?_⟩
      rw [hy.2.1, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 hs) ht
    obtain ⟨q, hq, hqp, hq0⟩ := hg.exists_second_zero
      (Piece.contMDiff_cutSign hφ.contMDiff).continuous.continuousOn hpr
      ((hsign 1 one_ne_zero).mono fun y hy => by simpa using hy)
      ((hsign (-1) (by norm_num)).mono fun y hy => by linarith) hps
    rw [hgr] at hq
    refine absurd hlt (not_lt.2 ?_)
    have hsub : ({p, q} : Set N) ⊆ C ∩ {y | 0 ≤ P.cutHeight φ δ y} ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0} := by
      rintro y (rfl | rfl)
      exacts [⟨⟨hp, hp0.ge⟩, hp0, hps⟩, ⟨⟨hq.1, hq.2.ge⟩, hq.2, hq0⟩]
    exact (ncard_pair (Ne.symm hqp)).ge.trans (ncard_le_ncard hsub
      (hfin.subset fun y hy => ⟨hCD hy.1.1, hy.2⟩))
  have hex : ∃ C ∈ connectedComponentIn T '' (B ∩ T), (∀ i, Disjoint C {y | F.core i y = 0}) ∧
      ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ C, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0 := by
    by_contra! hall
    have hall' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C ∈ connectedComponentIn T '' (B ∩ T),
        (∀ i, Disjoint C {y | F.core i y = 0}) →
        ¬ ∀ y ∈ C, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0 := by
      refine (eventually_all_finite hfinB).2 fun C hC => ?_
      by_cases hfree : ∀ i, Disjoint C {y | F.core i y = 0}
      · exact (hall C hC hfree).mono fun δ h _ hno =>
          let ⟨y, hy, hy0, hys⟩ := h; hno y hy hy0 hys
      · exact .of_forall fun δ h => absurd h hfree
    obtain ⟨δ, ⟨C, hC, hfree, h⟩, hδ⟩ := (hmain.and_eventually hall').exists
    exact hδ C hC hfree h
  obtain ⟨_, ⟨z, hz, rfl⟩, hfree, hfreq⟩ := hex
  exact ⟨z, hz.2, hz.1, hfree, hfreq⟩

/-- If the frame is not in position, some open piece off the cores has at arbitrarily small widths
a rim that crosses no new suture. -/
theorem exists_free_piece (hnot : ¬ F.IsPositioned φ) :
    ∃ z ∈ discSet P F.core F.disc ∩ P.openCut φ,
      (∀ i, Disjoint (F.openPiece φ z)
        {y | F.core i y = 0}) ∧
      ∃ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ y ∈ F.openPiece φ z,
          P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0 := by
  obtain ⟨z, hz, -, h⟩ := hpos.exists_free_piece_mem hφ (B := univ) fun h =>
    hnot ⟨hpos, h.mono fun δ hδ x hx hd =>
      not_lt.1 fun hlt => hδ ⟨x, hx, mem_univ x, hd, hlt⟩⟩
  exact ⟨z, hz, h⟩

end Frame.IsTransversal

end Canon.Sutured

end
