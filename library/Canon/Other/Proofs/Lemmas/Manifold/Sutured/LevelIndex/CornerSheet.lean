import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCharts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerSutures

/-!
# Discs in the sheets and in the collar of a cornered cut

A disc of the copies of the sheet with its rim in the old edge is a component of a copy, so a
component of the sheet is a disc and meets the sutures, and so does the rim of the disc. A disc
in the edge of the collar that holds a suture component has one copy of a component of the sheet
inside, which so is a disc with one circle of the rim: the edge component is a sphere with one
suture and nothing to fill.

Original definition: the disc hypotheses in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.sheet_disc_cornerCut`
* `Canon.Sutured.CutCollar.Bounds.IsThin.collarDiscsClean`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.CutCollar.Bounds.IsThin

open Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

/-- A disc of the sheets with its rim in the old edge has a suture on the rim. -/
theorem sheet_disc_cornerCut (hφ : P.IsSheet φ)
    (hdisc : ∀ x ∈ P.sheet φ,
      Nonempty (connectedComponentIn (P.sheet φ) x ≃ₜ closedBall (0 : ℂ) 1) →
        (connectedComponentIn (P.sheet φ) x ∩ P.sutures).Nonempty)
    {f : ℂ → N} (hf : IsDiscMap f)
    (hfs : MapsTo f (closedBall 0 1) (Sutured.sheet (P.cornerCut φ c ε)))
    (hfe : MapsTo f (sphere 0 1) P.edge) : ∃ w ∈ sphere (0 : ℂ) 1, f w ∈ P.sutures := by
  classical
  have hE := hB.hasPlaneCharts_edge hφ true
  set W := C.wall (ε / c)
  obtain ⟨hW0, hW8⟩ := C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width
  have hf0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  -- the disc is in one copy
  obtain ⟨e, he⟩ : ∃ e, MapsTo f (closedBall 0 1) (P.cornerCopy φ c ε e) := by
    have hcl : ∀ e, IsClosed {y | 0 ≤ (bif e then 1 else -1 : ℝ) * (φ y).im} := fun e =>
      isClosed_le continuous_const
        (continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hf.isPreconnected_image _ _
      (hcl true) (hcl false) (fun y _ => (le_total 0 (φ y).im).imp (fun h => by simpa using h)
        fun h => by simpa using h)
      (eq_empty_iff_forall_notMem.2 fun y ⟨⟨z, hz, hzy⟩, h1, h2⟩ =>
        disjoint_left.1 (hB.disjoint_cornerCopy hφ)
          (show y ∈ P.cornerCopy φ c ε true from ⟨hzy ▸ hfs hz, h1⟩)
          ⟨hzy ▸ hfs hz, h2⟩) with h | h
    exacts [⟨true, fun z hz => ⟨hfs hz, h (mem_image_of_mem f hz)⟩⟩,
      ⟨false, fun z hz => ⟨hfs hz, h (mem_image_of_mem f hz)⟩⟩]
  have hfm : MapsTo f (closedBall 0 1) (P.cornerCut φ c ε true).edge :=
    fun z hz => cornerCopy_subset_edge e (he hz)
  -- the disc is a component of the copy
  obtain ⟨hTo, hTcl⟩ := hB.isPreconnected_component_cornerCopy_diff hφ (he hf0)
  set T := connectedComponentIn (P.cornerCopy φ c ε e) (f 0)
  have hfT : f '' closedBall 0 1 ⊆ T :=
    hf.isPreconnected_image.subset_connectedComponentIn (mem_image_of_mem f hf0) he.image_subset
  have hTf : T = f '' closedBall 0 1 := by
    refine (hTcl.trans (hf.isCompact_image.isClosed.closure_subset_iff.2 ?_)).antisymm hfT
    refine (hf.subset_image_ball_of_meets_closure hE hfm hTo
      (sdiff_subset.trans ((connectedComponentIn_subset _ _).trans (cornerCopy_subset_edge e)))
      (disjoint_left.2 fun z hz ⟨w, hw, hwz⟩ => hz.2 (hwz ▸ hfe hw)) ⟨f 0, ?_, ?_⟩).trans
        (image_mono ball_subset_closedBall)
    · exact hTcl (mem_connectedComponentIn (he hf0))
    · exact mem_image_of_mem f (mem_ball_self one_pos)
  -- so the component of the sheet is a disc
  obtain ⟨H, -, hH⟩ := hB.exists_copyGraph hφ e
  let k : closedBall (0 : ℂ) 1 → P.sheet φ := fun z => H ⟨f z, he z.2⟩
  have hkc : Continuous k := H.continuous.comp (hf.continuousOn.domRestrict.subtype_mk _)
  set x := (k ⟨0, hf0⟩).1
  have hK : range (fun z => (k z).1) = connectedComponentIn (P.sheet φ) x := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      exact (isPreconnected_range (continuous_subtype_val.comp hkc)).subset_connectedComponentIn
        ⟨_, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact (k z).2)
    · have hvs : v ∈ P.sheet φ := connectedComponentIn_subset _ _ hv
      have hK' : IsPreconnected
          (Subtype.val ⁻¹' connectedComponentIn (P.sheet φ) x : Set (P.sheet φ)) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 (connectedComponentIn_subset _ _)]
        exact isPreconnected_connectedComponentIn
      have hvT : (H.symm ⟨v, hvs⟩).1 ∈ T :=
        (hK'.image (fun w => (H.symm w).1)
          (continuous_subtype_val.comp H.symm.continuous).continuousOn).subset_connectedComponentIn
          ⟨k ⟨0, hf0⟩, mem_connectedComponentIn (k ⟨0, hf0⟩).2,
            congrArg Subtype.val (H.symm_apply_apply _)⟩
          (by rintro _ ⟨w, -, rfl⟩; exact (H.symm w).2) ⟨⟨v, hvs⟩, hv, rfl⟩
      obtain ⟨z, hz, hzv⟩ := hTf.le hvT
      exact ⟨⟨z, hz⟩, congrArg Subtype.val (show k ⟨z, hz⟩ = ⟨v, hvs⟩ by
        rw [← H.apply_symm_apply ⟨v, hvs⟩]
        exact congrArg H (Subtype.ext hzv))⟩
  have hki : Injective fun z => (k z).1 := fun a b h => Subtype.ext
    (hf.injOn a.2 b.2 (congrArg Subtype.val (H.injective (Subtype.ext h))))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨m, hmK, hm⟩ := hdisc x (k ⟨0, hf0⟩).2 ⟨((((continuous_subtype_val.comp
    hkc).isClosedEmbedding hki).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hK)).symm⟩
  let m' : P.rim φ := ⟨m, hm.1, (connectedComponentIn_subset _ _ hmK).2⟩
  -- the seam point of a suture point of the rim is on the rim of the disc
  set ς : ℝ := bif e then 1 else -1
  have hmem := hB.seamPoint_mem_cornerCopy hφ e m'
  have hyT : C.seamPoint c ε e m' ∈ f '' closedBall 0 1 := by
    have h := hH ⟨_, hmem⟩ m' _ rfl
    rw [show m'.1 = m from rfl, ← connectedComponentIn_eq hmK, ← hK] at h
    obtain ⟨z, hz⟩ := h
    exact ⟨z, z.2, congrArg Subtype.val (H.injective (Subtype.ext hz))⟩
  obtain ⟨w, hw, hwy⟩ := hyT
  refine ⟨w, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).lt_or_eq.resolve_left
    fun hlt => ?_), hwy ▸ ⟨(C.line _).2, (C.sign_window_eq_zero_iff m' _).2 hm.2⟩⟩
  -- the inside is off the old edge
  obtain ⟨O, hO, hOe⟩ := hf.exists_isOpen_inter_eq hE hfm
  have hcont : Continuous fun t : ℝ => (C.line (m', t * (ς * W))).1 :=
    continuous_subtype_val.comp (C.continuous_line.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have hyO : C.seamPoint c ε e m' ∈ O :=
    hwy ▸ (hOe.ge (mem_image_of_mem f (mem_ball_zero_iff.2 hlt))).2
  have h1 : (fun t : ℝ => (C.line (m', t * (ς * W))).1) ⁻¹' O ∈ 𝓝[<] (1 : ℝ) :=
    nhdsWithin_le_nhds ((hO.preimage hcont).mem_nhds (by
      show (C.line (m', 1 * (ς * W))).1 ∈ O
      rwa [one_mul]))
  obtain ⟨t, htO, ht⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem h1 (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)))
  have habs : |t * (ς * W)| = t * W := by rw [abs_mul, abs_of_pos ht.1, hB.abs_side_mul_wall]
  have hlt' : t * W < W := mul_lt_of_lt_one_left hW0 ht.2
  obtain ⟨v, hv, hvt⟩ := hOe.le ⟨(hB.line_mem_edge hφ m' (habs.trans_le hlt'.le)).1, htO⟩
  obtain ⟨l, s, hs, hls⟩ := (hB.mem_seam_iff hφ).1
    ⟨(C.line (m', t * (ς * W))).2, hvt ▸ hfs (ball_subset_closedBall hv)⟩
  have h' := congrArg Prod.snd (C.isOpenEmbedding_window.injective (Subtype.ext hls))
  simp only at h'
  rw [h', CutCollar.middle_eq (show |t * (ς * W)| ≤ 1 / 2 by linarith)] at hs
  exact hlt'.ne (habs.symm.trans hs)

omit hB [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The seam points are on the lines of the window. -/
private theorem seamPoint_mem_segment (e : Bool) (l : P.rim φ) (u : ℝ) :
    C.seamPoint c ε e l ∈ (fun v => (C.line (l, v)).1) ''
      uIcc u ((bif e then 1 else -1) * C.wall (ε / c)) :=
  ⟨_, right_mem_uIcc, rfl⟩

/-- A disc of the edge of the collar with a suture component as rim has one of the copies over
its component of the sheet inside and the other outside, and this component has one circle of the
rim. -/
private theorem exists_copy_inside (hφ : P.IsSheet φ)
    (hE : HasPlaneCharts (P.cornerCut φ c ε true).edge) {l₀ : P.rim φ} {u₀ : ℝ}
    (hu₀ : |u₀| ≤ C.wall (ε / c))
    (hx : (C.line (l₀, u₀)).1 ∈ (P.cornerCut φ c ε true).sutures)
    {G : ℂ → N} (hG : IsDiscMap G)
    (hGm : MapsTo G (closedBall 0 1) (P.cornerCut φ c ε true).edge)
    (hGs : G '' sphere 0 1 =
      connectedComponentIn (P.cornerCut φ c ε true).sutures (C.line (l₀, u₀)).1) :
    ∃ e, C.copyOver c ε e l₀ ⊆ G '' closedBall 0 1 ∧
      Disjoint (C.copyOver c ε (!e) l₀ \ P.edge) (G '' closedBall 0 1) ∧
      ∀ l : P.rim φ, l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1 →
        l.1 ∈ connectedComponentIn (P.rim φ) l₀.1 := by
  set W := C.wall (ε / c)
  have hW0 : 0 < W := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1
  set edge' := (P.cornerCut φ c ε true).edge
  set S := connectedComponentIn (P.cornerCut φ c ε true).sutures (C.line (l₀, u₀)).1
  set T := fun e => C.copyOver c ε e l₀
  set seg := fun (l : P.rim φ) (u : ℝ) (e : Bool) =>
    (fun v => (C.line (l, v)).1) '' uIcc u ((bif e then 1 else -1) * W)
  have hTe : ∀ e, T e ⊆ edge' := fun e =>
    (copyOver_subset e l₀).trans (cornerCopy_subset_edge e)
  have hxS : (C.line (l₀, u₀)).1 ∈ S := mem_connectedComponentIn hx
  have hSG : S ⊆ G '' closedBall 0 1 := hGs ▸ image_mono sphere_subset_closedBall
  have hGF : G '' closedBall 0 1 ⊆ C.edgeOver c ε l₀ :=
    hB.subset_edgeOver hφ hG.isPreconnected_image hGm.image_subset hu₀ (hSG hxS)
  have hball : ∀ {z}, z ∈ G '' ball 0 1 → z ∉ S := fun {z} ⟨a, ha, hav⟩ hz => by
    obtain ⟨b, hb, hbv⟩ := hGs.ge hz
    rw [hG.injOn (ball_subset_closedBall ha) (sphere_subset_closedBall hb) (hav.trans hbv.symm),
      mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hb] at ha
    exact lt_irrefl _ ha
  have hT : ∀ e, IsPreconnected (T e \ P.edge) ∧ T e ⊆ closure (T e \ P.edge) ∧
      (T e \ P.edge).Nonempty := fun e => hB.copyOver_diff_edge hφ e l₀
  have hA : ∀ e, IsPreconnected (T e \ S) ∧ T e \ P.edge ⊆ T e \ S := fun e => by
    have h : T e \ P.edge ⊆ T e \ S := sdiff_subset_sdiff_right fun z hz =>
      (collar_sutures_subset (connectedComponentIn_subset _ _ hz)).2
    exact ⟨(hT e).1.subset_closure h (sdiff_subset.trans (hT e).2.1), h⟩
  -- what is joined to a copy off the suture is inside with it
  have hjoin : ∀ {A} {e}, IsPreconnected A → A ⊆ edge' → Disjoint A S → T e \ P.edge ⊆ A →
      ∀ y ∈ A, (y ∈ G '' ball 0 1 ↔ T e \ P.edge ⊆ G '' ball 0 1) :=
    fun {A e} hA' hAe hAS hTA y hy => by
    rcases hG.subset_or_disjoint_of_disjoint_rim hE hGm hA' hAe (hGs.symm ▸ hAS) with h | h
    · exact iff_of_true (h hy) (hTA.trans h)
    · obtain ⟨z, hz⟩ := (hT e).2.2
      exact iff_of_false (fun hy' => disjoint_left.1 h hy (image_mono ball_subset_closedBall hy'))
        fun h' => disjoint_left.1 h (hTA hz) (image_mono ball_subset_closedBall (h' hz))
  have hcopy : ∀ e, ∀ y ∈ T e \ S, (y ∈ G '' ball 0 1 ↔ T e \ P.edge ⊆ G '' ball 0 1) :=
    fun e => hjoin (hA e).1 (sdiff_subset.trans (hTe e)) disjoint_sdiff_left (hA e).2
  have hline : ∀ {l : P.rim φ} {u : ℝ} {e}, l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1 →
      |u| ≤ W → Disjoint (seg l u e) S →
      ((C.line (l, u)).1 ∈ G '' ball 0 1 ↔ T e \ P.edge ⊆ G '' ball 0 1) :=
    fun {l u e} hl hu hd => by
    have hv : C.seamPoint c ε e l ∈ seg l u e := seamPoint_mem_segment e l u
    have hv' : C.seamPoint c ε e l ∈ T e \ S :=
      ⟨(hB.seamPoint_mem_copyOver_iff hφ e l₀ l).2 hl, disjoint_left.1 hd hv⟩
    refine hjoin (IsPreconnected.union _ hv hv' ?_ (hA e).1) (union_subset ?_
      (sdiff_subset.trans (hTe e))) (hd.union_left disjoint_sdiff_left)
      ((hA e).2.trans subset_union_right) _ (Or.inl ⟨u, left_mem_uIcc, rfl⟩)
    · exact isPreconnected_uIcc.image _ (continuous_subtype_val.comp (C.continuous_line.comp
        (Continuous.prodMk_right l))).continuousOn
    · rintro _ ⟨v, hv, rfl⟩
      exact (hB.line_mem_edge hφ l (abs_le.2 (uIcc_subset_Icc (abs_le.1 hu)
        (abs_le.1 (hB.abs_side_mul_wall e).le) hv))).1
  -- exactly one copy is inside
  obtain ⟨e, he⟩ : ∃ e, T e \ P.edge ⊆ G '' ball 0 1 := by
    have h0 : G 0 ∈ G '' ball 0 1 := mem_image_of_mem G (mem_ball_self one_pos)
    rcases hGF (image_mono ball_subset_closedBall h0) with h | ⟨l, u, hu, hl, hlZ⟩
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact ⟨e, (hcopy e _ ⟨he, hball h0⟩).1 h0⟩
    · obtain ⟨e, hd⟩ := hB.exists_disjoint_segment hφ hu₀ hx hu (hl.symm ▸ hball h0)
      exact ⟨e, (hline hlZ hu (hd e (Or.inl rfl))).1 (hl.symm ▸ h0)⟩
  have hne : ¬ T (!e) \ P.edge ⊆ G '' ball 0 1 := fun he' => by
    have hall : ∀ e', T e' \ P.edge ⊆ G '' ball 0 1 := fun e' => by
      rcases Bool.eq_or_eq_not e' e with rfl | rfl
      exacts [he, he']
    have hcov : C.edgeOver c ε l₀ ⊆ G '' closedBall 0 1 := fun y hy => by
      by_cases hyS : y ∈ S
      · exact hSG hyS
      refine image_mono ball_subset_closedBall ?_
      rcases hy with h | ⟨l, u, hu, rfl, hlZ⟩
      · obtain ⟨e', he'⟩ := mem_iUnion.1 h
        exact (hcopy e' _ ⟨he', hyS⟩).2 (hall e')
      · obtain ⟨e', hd⟩ := hB.exists_disjoint_segment hφ hu₀ hx hu hyS
        exact (hline hlZ hu (hd e' (Or.inl rfl))).2 (hall e')
    obtain ⟨g, hg, hgG⟩ := hG.exists_codRestrict hGm
    obtain ⟨ch, hch⟩ := hE (g 1)
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 ch.open_target _ (ch.map_source hch)
    set U := ch.symm '' ball (ch (g 1)) r
    have hU : IsOpen U := ch.isOpen_image_symm_of_subset_target isOpen_ball hrt
    have hU1 : g 1 ∈ U := ⟨ch (g 1), mem_ball_self hr, ch.left_inv hch⟩
    have hUp : IsPreconnected (Subtype.val '' U) :=
      ((convex_ball (ch (g 1)) r).isPreconnected.image _ (ch.continuousOn_symm.mono hrt)).image _
        continuous_subtype_val.continuousOn
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hG1 : G 1 ∈ Subtype.val '' U := ⟨g 1, hU1, hgG 1 h1⟩
    have hA' := hB.subset_edgeOver hφ (hUp.union (G 1) hG1 (mem_image_of_mem G h1)
      hG.isPreconnected_image) (union_subset (Subtype.coe_image_subset _ _) hGm.image_subset)
      hu₀ (Or.inr (hSG hxS))
    refine hg.notMem_interior hE (z := 1) norm_one
      (mem_interior.2 ⟨U, fun v hv => ?_, hU, hU1⟩)
    obtain ⟨z, hz, hzv⟩ := hcov (hA' (Or.inl (mem_image_of_mem Subtype.val hv)))
    exact ⟨z, hz, Subtype.ext ((hgG z hz).trans hzv)⟩
  refine ⟨e, (hT e).2.1.trans (hG.isCompact_image.isClosed.closure_subset_iff.2
    (he.trans (image_mono ball_subset_closedBall))), ?_, fun l hl => ?_⟩
  · exact ((hG.subset_or_disjoint_of_disjoint_rim hE hGm (hA _).1 (sdiff_subset.trans (hTe _))
      (hGs.symm ▸ disjoint_sdiff_left)).resolve_left fun h => hne ((hA _).2.trans h)).mono_left
        (hA _).2
  · -- another circle of the rim would join the copies
    by_contra hlK
    have h0 : |(0 : ℝ)| ≤ W := by simpa using hW0.le
    have hnot : (C.line (l, 0)).1 ∉ S := fun h => by
      rw [show S = _ from hB.connectedComponentIn_sutures hφ hu₀ hx] at h
      obtain ⟨-, l', u', hu', he', hl'⟩ := h
      exact hlK ((hB.line_inj hu' h0 he').1 ▸ hl')
    obtain ⟨e', hd⟩ := hB.exists_disjoint_segment hφ hu₀ hx h0 hnot
    exact hne ((hline hl h0 (hd _ (Or.inr hlK))).1 ((hline hl h0 (hd e (Or.inr hlK))).2 he))

/-- The copy inside such a disc is itself a disc with its seam as rim. -/
private theorem exists_disc_eq_copyOver (hφ : P.IsSheet φ)
    (hE : HasPlaneCharts (P.cornerCut φ c ε true).edge) {l₀ : P.rim φ} {G : ℂ → N}
    (hG : IsDiscMap G) (hGm : MapsTo G (closedBall 0 1) (P.cornerCut φ c ε true).edge)
    (hGF : G '' closedBall 0 1 ⊆ C.edgeOver c ε l₀) {e : Bool}
    (hin : C.copyOver c ε e l₀ ⊆ G '' closedBall 0 1)
    (hout : Disjoint (C.copyOver c ε (!e) l₀ \ P.edge) (G '' closedBall 0 1))
    (hrim : ∀ l : P.rim φ, l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1 →
      l.1 ∈ connectedComponentIn (P.rim φ) l₀.1) :
    ∃ D : ℂ → N, IsDiscMap D ∧ D '' closedBall 0 1 = C.copyOver c ε e l₀ ∧
      D '' sphere 0 1 = C.copyOver c ε e l₀ ∩ P.edge := by
  set W := C.wall (ε / c)
  set T := fun e => C.copyOver c ε e l₀
  have hTe : ∀ e, T e ⊆ (P.cornerCut φ c ε true).edge := fun e =>
    (copyOver_subset e l₀).trans (cornerCopy_subset_edge e)
  -- the seam of the copy is a circle
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq hφ.isCompact_rim hφ.hasArcs_rim l₀.2
  let m : Circle → P.rim φ := fun θ =>
    ⟨γ θ, connectedComponentIn_subset _ _ (hγr.le (mem_range_self θ))⟩
  have hseam : range (fun θ => C.seamPoint c ε e (m θ)) = T e ∩ P.edge := by
    ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨(hB.seamPoint_mem_copyOver_iff hφ e l₀ _).2 (connectedComponentIn_mono _
        P.rim_subset_sheet (hγr.le (mem_range_self θ))), (C.line _).2⟩
    · rintro ⟨hy, hy0⟩
      obtain ⟨l, rfl⟩ := hB.exists_eq_seamPoint hφ (copyOver_subset e l₀ hy) hy0
      obtain ⟨θ, hθ⟩ := hγr.ge (hrim l ((hB.seamPoint_mem_copyOver_iff hφ e l₀ l).1 hy))
      exact ⟨θ, congrArg (C.seamPoint c ε e) (Subtype.ext hθ)⟩
  obtain ⟨D, hD, hDs, hDG⟩ := hG.exists_disc_of_circle
    (γ := fun θ => C.seamPoint c ε e (m θ))
    (continuous_subtype_val.comp (C.continuous_line.comp
      ((γ.continuous.subtype_mk _).prodMk continuous_const)))
    (fun a b h => hγi (congrArg Subtype.val
      (hB.line_inj (hB.abs_side_mul_wall e).le (hB.abs_side_mul_wall e).le h).1))
    (hseam.trans_subset (inter_subset_left.trans hin))
  rw [hseam] at hDs
  have hDm : MapsTo D (closedBall 0 1) (P.cornerCut φ c ε true).edge := fun z hz =>
    hGm.image_subset (hDG (mem_image_of_mem D hz))
  have hd' : Disjoint (T (!e)) (T e) := by
    refine Disjoint.mono (copyOver_subset _ _) (copyOver_subset _ _) ?_
    cases e
    exacts [hB.disjoint_cornerCopy hφ, (hB.disjoint_cornerCopy hφ).symm]
  obtain ⟨hTo, hTcl, hTne⟩ := hB.copyOver_diff_edge hφ (!e) l₀
  -- what is joined to the other copy off the seam is outside
  have hno : ∀ {A}, IsPreconnected A → A ⊆ (P.cornerCut φ c ε true).edge →
      Disjoint A (T e ∩ P.edge) → T (!e) \ P.edge ⊆ A → Disjoint A (D '' ball 0 1) :=
    fun {A} hA hAe hAS hTA => by
    refine (hD.subset_or_disjoint_of_disjoint_rim hE hDm hA hAe (hDs.symm ▸ hAS)).elim
      (fun h => ?_) fun h => h.mono_right (image_mono ball_subset_closedBall)
    obtain ⟨z, hz⟩ := hTne
    exact (disjoint_left.1 hout hz
      (hDG (image_mono ball_subset_closedBall (h (hTA hz))))).elim
  have hinside : D '' ball 0 1 ⊆ T e := fun y hy => by
    by_contra hyT
    rcases hGF (hDG (image_mono ball_subset_closedBall hy)) with h | ⟨l, u, hu, hl, hlZ⟩
    · obtain ⟨e', he'⟩ := mem_iUnion.1 h
      rcases Bool.eq_or_eq_not e' e with rfl | rfl
      · exact hyT he'
      · exact disjoint_left.1 (hno (isPreconnected_connectedComponentIn) (hTe _)
          (hd'.mono_right inter_subset_left) sdiff_subset) he' hy
    · -- a segment to the other copy misses the seam
      set seg := (fun v => (C.line (l, v)).1) '' uIcc u ((bif !e then 1 else -1) * W)
      have hvs : C.seamPoint c ε (!e) l ∈ seg := seamPoint_mem_segment _ l u
      have hsegW : ∀ v ∈ uIcc u ((bif !e then 1 else -1) * W), |v| ≤ W := fun v hv =>
        abs_le.2 (uIcc_subset_Icc (abs_le.1 hu) (abs_le.1 (hB.abs_side_mul_wall _).le) hv)
      refine disjoint_left.1 (hno (IsPreconnected.union _ hvs
        ((hB.seamPoint_mem_copyOver_iff hφ (!e) l₀ l).2 hlZ) ?_
        isPreconnected_connectedComponentIn) (union_subset ?_ (hTe _)) (Disjoint.union_left ?_
          (hd'.mono_right inter_subset_left)) (sdiff_subset.trans subset_union_right))
        (Or.inl ⟨u, left_mem_uIcc, hl⟩) hy
      · exact isPreconnected_uIcc.image _ (continuous_subtype_val.comp (C.continuous_line.comp
          (Continuous.prodMk_right l))).continuousOn
      · rintro _ ⟨v, hv, rfl⟩
        exact (hB.line_mem_edge hφ l (hsegW v hv)).1
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ hvT
      obtain ⟨l', hl'⟩ := hB.exists_eq_seamPoint hφ (copyOver_subset e l₀ hvT.1) hvT.2
      obtain ⟨rfl, h⟩ := hB.line_inj (hB.abs_side_mul_wall e).le (hsegW v hv) hl'
      have hflip : (bif e then (1 : ℝ) else -1) = -(bif !e then 1 else -1) := by cases e <;> simp
      rw [← h, hflip, neg_mul] at hv
      obtain rfl := hB.eq_neg_of_neg_mem_uIcc hu hv
      refine hyT (hl ▸ ?_)
      rw [← neg_mul, ← hflip]
      exact (hB.seamPoint_mem_copyOver_iff hφ e l₀ _).2 hlZ
  obtain ⟨hTo', hTcl', -⟩ := hB.copyOver_diff_edge hφ e l₀
  refine ⟨D, hD, Subset.antisymm ?_ (hTcl'.trans (hD.isCompact_image.isClosed.closure_subset_iff.2
    ((hD.subset_image_ball_of_meets_closure hE hDm hTo' (sdiff_subset.trans (hTe e))
      (disjoint_left.2 fun z hz hz' => hz.2 (hDs.le hz').2)
      ⟨D 0, hTcl' (hinside ?_), ?_⟩).trans (image_mono ball_subset_closedBall)))), hDs⟩
  · rw [← ball_union_sphere, image_union]
    exact union_subset hinside (hDs.trans_subset inter_subset_left)
  all_goals exact mem_image_of_mem D (mem_ball_self one_pos)

/-- With one circle of the rim and a disc that is one of its copies the edge over a component of the
sheet is a sphere. -/
private theorem nonempty_edgeOver_homeomorph_sphere (hφ : P.IsSheet φ) {l₀ : P.rim φ} {e : Bool}
    {D : ℂ → N} (hD : IsDiscMap D) (hDc : D '' closedBall 0 1 = C.copyOver c ε e l₀)
    (hDs : D '' sphere 0 1 = C.copyOver c ε e l₀ ∩ P.edge)
    (hrim : ∀ l : P.rim φ, l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1 →
      l.1 ∈ connectedComponentIn (P.rim φ) l₀.1) :
    Nonempty (C.edgeOver c ε l₀ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  choose D' hD' hD'c hD's using hB.exists_disc_copyOver hφ hD hDc hDs
  set W := C.wall (ε / c)
  have hW0 : 0 < W := (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq hφ.isCompact_rim hφ.hasArcs_rim l₀.2
  let m : Circle → P.rim φ := fun θ =>
    ⟨γ θ, connectedComponentIn_subset _ _ (hγr.le (mem_range_self θ))⟩
  have hmZ : ∀ θ, (m θ).1 ∈ connectedComponentIn (P.sheet φ) l₀.1 := fun θ =>
    connectedComponentIn_mono _ P.rim_subset_sheet (hγr.le (mem_range_self θ))
  have hms : ∀ l : P.rim φ, l.1 ∈ connectedComponentIn (P.sheet φ) l₀.1 → ∃ θ, m θ = l :=
    fun l hl => (hγr.ge (hrim l hl)).imp fun θ hθ => Subtype.ext hθ
  let Bd : Circle × I → N := fun p => (C.line (m p.1, (2 * p.2.1 - 1) * W)).1
  have hBdW : ∀ t : I, |(2 * t.1 - 1) * W| ≤ W := fun t => by
    rw [abs_mul, abs_of_pos hW0]
    exact mul_le_of_le_one_left hW0.le (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  have hend : ∀ (b : Bool) (t : I), t.1 = (bif b then 1 else 0) →
      Bd '' {p | p.2 = t} = C.copyOver c ε b l₀ ∩ P.edge := fun b t ht => by
    have h : (2 * t.1 - 1) * W = (bif b then 1 else -1) * W := by
      rw [ht]; cases b <;> norm_num
    ext y
    constructor
    · rintro ⟨⟨θ, _⟩, rfl, rfl⟩
      simp only [Bd, h]
      exact ⟨(hB.seamPoint_mem_copyOver_iff hφ b l₀ _).2 (hmZ θ), (C.line _).2⟩
    · rintro ⟨hy, hy0⟩
      obtain ⟨l, rfl⟩ := hB.exists_eq_seamPoint hφ (copyOver_subset b l₀ hy) hy0
      obtain ⟨θ, rfl⟩ := hms l ((hB.seamPoint_mem_copyOver_iff hφ b l₀ l).1 hy)
      exact ⟨(θ, t), rfl, by simp only [Bd, h]; rfl⟩
  have hband : range Bd = C.bandOver c ε l₀ := by
    ext y
    constructor
    · rintro ⟨⟨θ, t⟩, rfl⟩
      exact ⟨_, _, hBdW t, rfl, hmZ θ⟩
    · rintro ⟨l, u, hu, rfl, hlZ⟩
      obtain ⟨θ, rfl⟩ := hms l hlZ
      obtain ⟨h1, h2⟩ := abs_le.1 hu
      refine ⟨(θ, ⟨(u / W + 1) / 2, ?_, ?_⟩), ?_⟩
      · linarith [(div_le_div_iff_of_pos_right hW0).2 h1, neg_div W W, div_self hW0.ne']
      · linarith [(div_le_div_iff_of_pos_right hW0).2 h2, div_self hW0.ne']
      · simp only [Bd]
        rw [show (2 * ((u / W + 1) / 2) - 1) * W = u by
          rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, div_mul_cancel₀ _ hW0.ne']]
  have hinj : Injective Bd := fun p q h => by
    obtain ⟨h1, h2⟩ := hB.line_inj (hBdW p.2) (hBdW q.2) h
    refine Prod.ext (hγi (congrArg Subtype.val h1)) (Subtype.ext ?_)
    linarith [mul_right_cancel₀ hW0.ne' h2]
  have hmeet : ∀ b, D' b '' closedBall 0 1 ∩ range Bd ⊆ D' b '' sphere 0 1 := fun b y hy => by
    rw [hD's b, ← hD'c b]
    obtain ⟨p, rfl⟩ := hy.2
    exact ⟨hy.1, (C.line _).2⟩
  have hdisj : Disjoint (D' true '' closedBall 0 1) (D' false '' closedBall 0 1) := by
    rw [hD'c, hD'c]
    exact (hB.disjoint_cornerCopy hφ).mono (copyOver_subset _ _) (copyOver_subset _ _)
  obtain ⟨Θ⟩ := (hD' true).nonempty_homeomorph_sphere_of_band (hD' false) hdisj
    (B := Bd) (continuous_subtype_val.comp (C.continuous_line.comp
      (((show Continuous m from γ.continuous.subtype_mk _).comp continuous_fst).prodMk
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
          continuous_const).mul continuous_const))))
    hinj (by rw [hD's]; exact hend true 1 (by simp)) (by rw [hD's]; exact hend false 0 (by simp))
    (hmeet true) (hmeet false)
  exact ⟨(Homeomorph.setCongr (by
    rw [hD'c, hD'c, hband]
    ext y
    simp only [edgeOver, mem_union, mem_iUnion, Bool.exists_bool]
    tauto)).trans Θ⟩

/-- A disc of the edge of the collar holds no suture, save on a sphere with one suture. -/
theorem collarDiscsClean (hφ : P.IsSheet φ)
    {f : ℂ → N} (hf : IsDiscMap f)
    (hfs : MapsTo f (closedBall 0 1)
      ((P.cornerCut φ c ε true).edge \ (P.cornerCut φ c ε true).filled))
    {x : N} (hx : x ∈ (P.cornerCut φ c ε true).sutures)
    (hsub : connectedComponentIn (P.cornerCut φ c ε true).sutures x ⊆ f '' closedBall 0 1) :
    Nonempty (connectedComponentIn (P.cornerCut φ c ε true).edge x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      connectedComponentIn (P.cornerCut φ c ε true).edge x ∩ (P.cornerCut φ c ε true).sutures =
        connectedComponentIn (P.cornerCut φ c ε true).sutures x ∧
      Disjoint (connectedComponentIn (P.cornerCut φ c ε true).edge x)
        (P.cornerCut φ c ε true).filled := by
  have hE := hB.hasPlaneCharts_edge hφ true
  obtain ⟨γ, hγi, hγr⟩ := hB.exists_circle_sutures hφ true hx
  obtain ⟨G, hG, hGs, hGf⟩ := hf.exists_disc_of_circle γ.continuous hγi (hγr.trans_subset hsub)
  rw [show range γ = _ from hγr] at hGs
  obtain ⟨l₀, u₀, hu₀, rfl⟩ :=
    hB.exists_eq_line hφ (collar_sutures_subset hx).1 (collar_sutures_subset hx).2
  set edge' := (P.cornerCut φ c ε true).edge
  set S := connectedComponentIn (P.cornerCut φ c ε true).sutures (C.line (l₀, u₀)).1
  have hGm : MapsTo G (closedBall 0 1) edge' := fun z hz => by
    obtain ⟨w, hw, e⟩ := hGf (mem_image_of_mem G hz)
    exact e ▸ (hfs hw).1
  have hGF := hB.subset_edgeOver hφ hG.isPreconnected_image hGm.image_subset hu₀
    (image_mono sphere_subset_closedBall (hGs.ge (mem_connectedComponentIn hx)))
  obtain ⟨e, hin, hout, hrim⟩ := hB.exists_copy_inside hφ hE hu₀ hx hG hGm hGs
  obtain ⟨D, hD, hDc, hDs⟩ := hB.exists_disc_eq_copyOver hφ hE hG hGm hGF hin hout hrim
  obtain ⟨Θ⟩ := hB.nonempty_edgeOver_homeomorph_sphere hφ hD hDc hDs hrim
  have hFe : C.edgeOver c ε l₀ ⊆ edge' := union_subset
    (iUnion_subset fun b => (copyOver_subset b l₀).trans (cornerCopy_subset_edge b))
    fun y ⟨l, u, hu, hl, _⟩ => hl ▸ (hB.line_mem_edge hφ l hu).1
  have hxF : (C.line (l₀, u₀)).1 ∈ C.edgeOver c ε l₀ :=
    Or.inr ⟨l₀, u₀, hu₀, rfl, mem_connectedComponentIn ⟨l₀.2.1.ge, l₀.2.2⟩⟩
  have hFeq : connectedComponentIn edge' (C.line (l₀, u₀)).1 = C.edgeOver c ε l₀ := by
    refine Subset.antisymm (hB.subset_edgeOver hφ isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hu₀ (mem_connectedComponentIn (hFe hxF)))
      (IsPreconnected.subset_connectedComponentIn ?_ hxF hFe)
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) 1)
    exact isPreconnected_iff_preconnectedSpace.2
      (Θ.symm.surjective.denseRange.preconnectedSpace Θ.symm.continuous)
  have hSeq : S = _ := hB.connectedComponentIn_sutures hφ hu₀ hx
  have hFS : C.edgeOver c ε l₀ ∩ (P.cornerCut φ c ε true).sutures = S := by
    refine Subset.antisymm (fun y ⟨hyF, hys⟩ => ?_) fun y hy =>
      ⟨?_, connectedComponentIn_subset _ _ hy⟩
    · obtain ⟨l, u, hu, rfl⟩ :=
        hB.exists_eq_line hφ (collar_sutures_subset hys).1 (collar_sutures_subset hys).2
      refine hSeq.ge ⟨hys, l, u, hu, rfl, hrim l ?_⟩
      rcases hyF with h | ⟨l', u', hu', he', hl'⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        obtain ⟨l', hl'⟩ := hB.exists_eq_seamPoint hφ (copyOver_subset b l₀ hb)
          (collar_sutures_subset hys).2
        rw [← hl'] at hb
        exact (hB.line_inj (hB.abs_side_mul_wall b).le hu hl').1 ▸
          (hB.seamPoint_mem_copyOver_iff hφ b l₀ l').1 hb
      · exact (hB.line_inj hu' hu he').1 ▸ hl'
    · obtain ⟨-, l, u, hu, hl, hlK⟩ := hSeq.le hy
      exact Or.inr ⟨l, u, hu, hl,
        connectedComponentIn_mono _ P.rim_subset_sheet hlK⟩
  rw [hFeq]
  refine ⟨⟨Θ⟩, hFS, disjoint_left.2 fun y hyF hyf => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hsub (hFS.le ⟨hyF, Piece.cornerCut_filled_subset hyf⟩)
  exact (hfs hw).2 hyf

end Canon.Sutured.CutCollar.Bounds.IsThin

end
