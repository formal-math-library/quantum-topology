import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscUnion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutCount
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutPush
import Canon.Other.Proofs.Lemmas.Topology.CirclePreconnectedCompl

/-!
# The disc of a trivial curve without old sutures

A trivial curve whose crossings are carried by at most one chord bounds a disc that no suture of
the uncut pattern enters: a suture that enters either stays in the disc or closes up with the
segment of the chord inside a larger disc, so it is alone on a Metric.sphere and the other disc
serves.

## Main results

* `Canon.Sutured.IsCutLevel.exists_disc_avoiding`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured.IsCutLevel

variable {N : Type} [TopologicalSpace N] [T2Space N] {p : Pattern N} {q : Bool → Pattern N}
  {L : Set N} {b : Bool} {c γ : Set N} {f : ℂ → N}

omit [T2Space N] in
/-- A point of the old sutures on the edge of a pattern is on a suture of that pattern. -/
theorem mem_sutures_of_mem (h : IsCutLevel p q L) {x : N} (hx : x ∈ (q b).edge) (he : x ∈ p.edge)
    (hs : x ∈ p.sutures) : x ∈ (q b).sutures := by
  have hxb := h.edge_subset_side b hx
  by_cases hb : x ∈ (q !b).side
  · exact (h.sutures_seam x ⟨he, mem_sheet hxb hb⟩).1 hs b
  · exact (h.sutures_iff b x ⟨he, hxb⟩ hb).2 hs

omit [T2Space N] in
/-- A curve crosses the sutures of its pattern finitely often. -/
theorem finite_inter_sutures (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L) :
    (c ∩ (q b).sutures).Finite :=
  ((h.finite_sutures.subset fun _ hx => ⟨hx.2, hx.1.2⟩).union h.finite_seam).subset fun _ hx =>
    h.sutures_inter_subset b ⟨hx.2, (Pattern.subset_of_mem_curves L hc hx.1).2⟩

omit [T2Space N] in
/-- A chord meets the old edge in its two ends. -/
theorem inter_edge_eq_pair (h : IsCutLevel p q L) (hγ : γ ∈ sheetCurves q L) (hf : IsDiscMap f)
    (hup : f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = γ)
    (hlo : MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (seam p q)) : γ ∩ p.edge = {f 1, f (-1)} := by
  obtain ⟨x, hx, rfl⟩ := hγ
  have hp : f 1 ∈ connectedComponentIn (sheet q ∩ L) x ∩ p.edge :=
    ⟨hup ▸ mem_image_of_mem f ⟨by simp, by simp⟩, (hlo ⟨by simp, by simp⟩).1⟩
  have hm : f (-1) ∈ connectedComponentIn (sheet q ∩ L) x ∩ p.edge :=
    ⟨hup ▸ mem_image_of_mem f ⟨by simp, by simp⟩, (hlo ⟨by simp, by simp⟩).1⟩
  have hne : f 1 ≠ f (-1) := fun e => by
    have := hf.injOn (by simp) (by simp) e
    norm_num at this
  rcases h.sheet_arc_or_circle x hx with ⟨δ, -, hδ, hδe⟩ | ⟨δ, -, -, hδ, hδe⟩
  · obtain ⟨t, ht⟩ : f 1 ∈ range δ := hδ ▸ hp.1
    exact absurd (ht ▸ hp.2) (hδe t)
  · have key : connectedComponentIn (sheet q ∩ L) x ∩ p.edge ⊆ {δ 0, δ 1} := by
      rintro z ⟨hz, hze⟩
      rw [← hδ] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rcases (hδe t ht).1 hze with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    refine Subset.antisymm (fun y hy => ?_) (by rintro y (rfl | rfl); exacts [hp, hm])
    rcases key hp with e1 | e1 <;> rcases key hm with e2 | e2 <;> rcases key hy with e3 | e3
    all_goals first
      | exact absurd (e1.trans e2.symm) hne
      | exact Or.inl (e3.trans e1.symm)
      | exact Or.inr (e3.trans e2.symm)

omit [T2Space N] in
/-- When a suture on the component of a disc lies in some disc free of filled sutures, the other
disc of the rim has no point of the old sutures, if those of this suture are inside the first. -/
theorem exists_disc_of_component (h : IsCutLevel p q L) (hf : IsDiscMap f)
    (hfm : MapsTo f (closedBall 0 1) ((q b).edge \ (q b).filled)) {d : ℂ → N} (hd : IsDiscMap d)
    (hdm : MapsTo d (closedBall 0 1) ((q b).edge \ (q b).filled)) {y : N} (hy : y ∈ (q b).sutures)
    (hyK : y ∈ connectedComponentIn (q b).edge (f 0))
    (hsub : connectedComponentIn (q b).sutures y ⊆ d '' closedBall 0 1)
    (hin : ∀ z ∈ connectedComponentIn (q b).sutures y, z ∈ p.edge → z ∈ p.sutures →
      z ∈ f '' ball 0 1) :
    ∃ G : ℂ → N, IsDiscMap G ∧ MapsTo G (closedBall 0 1) ((q b).edge \ (q b).filled) ∧
      G '' Metric.sphere 0 1 = f '' Metric.sphere 0 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ p.edge → G z ∉ p.sutures := by
  obtain ⟨hK, hKS, hKF⟩ := h.suture_of_disc b d hd hdm y hy hsub
  rw [← connectedComponentIn_eq hyK] at hK hKS hKF
  obtain ⟨G, hG, hGK, hGs, hGb⟩ := hf.exists_compl_of_sphere (hfm.mono_right sdiff_subset) hK
  refine ⟨G, hG, fun z hz => ⟨connectedComponentIn_subset _ _ (hGK hz),
    disjoint_left.1 hKF (hGK hz)⟩, hGs, fun z hz he hs => ?_⟩
  have hC : G z ∈ connectedComponentIn (q b).sutures y :=
    hKS ▸ ⟨hGK hz, h.mem_sutures_of_mem (connectedComponentIn_subset _ _ (hGK hz)) he hs⟩
  have hball := hin _ hC he hs
  rw [← ball_union_sphere] at hz
  rcases hz with hz | hz
  · exact (hGb.subset (mem_image_of_mem G hz)).2 (image_mono ball_subset_closedBall hball)
  · obtain ⟨v, hv, e⟩ := hball
    obtain ⟨u, hu, e'⟩ := hGs.subset (mem_image_of_mem G hz)
    rw [← hf.injOn (sphere_subset_closedBall hu) (ball_subset_closedBall hv) (e'.trans e.symm),
      mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hv
    exact lt_irrefl _ hv

/-- A trivial curve whose crossings are those of at most one chord bounds a disc, free of filled
sutures, that no old suture enters. -/
theorem exists_disc_avoiding (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L)
    (ht : (q b).IsTrivial c) (hfew : (carriedChords p q L b c).ncard ≤ 1)
    (hx : (c ∩ (q b).sutures).ncard = 2 * (carriedChords p q L b c).ncard) :
    ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) ((q b).edge \ (q b).filled) ∧
      f '' Metric.sphere 0 1 = c ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ p.edge → f z ∉ p.sutures := by
  obtain ⟨f, hf, hfm, hfc⟩ := ht
  by_cases hgood : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ p.edge → f z ∉ p.sutures
  · exact ⟨f, hf, hfm, hfc, hgood⟩
  push Not at hgood
  obtain ⟨z₀, hz₀, hxe, hxp⟩ := hgood
  have hfX := hfm.mono_right (sdiff_subset (s := (q b).edge) (t := (q b).filled))
  have hxS := h.mem_sutures_of_mem (hfX hz₀) hxe hxp
  have hfin := h.finite_inter_sutures hc
  have hZ := h.hasPlaneCharts_edge b
  have hTX : (q b).sutures ⊆ (q b).edge := fun y hy => by
    rw [h.edge_eq]
    exact Or.inl (h.sutures_subset b hy)
  have hcomp : ∀ y, connectedComponentIn (q b).sutures y ⊆ (q b).edge := fun y =>
    (connectedComponentIn_subset _ _).trans hTX
  have hK : ∀ y ∈ f '' closedBall 0 1, y ∈ connectedComponentIn (q b).edge (f 0) :=
    hf.isPreconnected_image.subset_connectedComponentIn
      (mem_image_of_mem f (mem_closedBall_self zero_le_one)) hfX.image_subset
  have hcD : c ⊆ f '' closedBall 0 1 := hfc ▸ image_mono sphere_subset_closedBall
  rw [← hfc]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hfew with hk | hk
  · -- no crossings: the suture stays inside
    rw [hk, mul_zero, ncard_eq_zero hfin] at hx
    have hC : connectedComponentIn (q b).sutures (f z₀) ⊆ f '' ball 0 1 := by
      refine (hf.subset_or_disjoint_of_disjoint_rim hZ hfX isPreconnected_connectedComponentIn
        (hcomp _) ?_).resolve_right fun hd =>
          disjoint_left.1 hd (mem_connectedComponentIn hxS) (mem_image_of_mem f hz₀)
      rw [hfc]
      exact disjoint_left.2 fun y hy hyc =>
        eq_empty_iff_forall_notMem.1 hx y ⟨hyc, connectedComponentIn_subset _ _ hy⟩
    exact h.exists_disc_of_component hf hfm hf hfm hxS (hK _ (mem_image_of_mem f hz₀))
      (hC.trans (image_mono ball_subset_closedBall)) fun z hz _ _ => hC hz
  -- one chord with its segment
  obtain ⟨γ, hγ⟩ := ncard_eq_one.1 hk
  obtain ⟨⟨hγs, d, hd, hdm, hup, hlo⟩, hγc, y, hyγ, hyS⟩ : γ ∈ carriedChords p q L b c := hγ ▸ rfl
  set S := d '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  have hSseam : S ⊆ seam p q \ p.sutures := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hlo hw).1, fun hs => (hlo hw).2 (Or.inl (Or.inl hs))⟩
  have hSc : IsPreconnected S := isPreconnected_lower_semicircle.image d
    (hd.continuousOn.mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le)
  have hends := h.inter_edge_eq_pair hγs hd hup (hlo.mono_right sdiff_subset)
  have hSmem : ∀ w ∈ ({d 1, d (-1)} : Set N), w ∈ S := by
    rintro _ (rfl | rfl) <;> exact mem_image_of_mem d ⟨by simp, by simp⟩
  have hST : S ⊆ (q b).sutures := h.sutures_preconnected b S hSseam hSc
    ⟨y, hSmem y (hends.subset ⟨hyγ, (h.sutures_subset b hyS).1⟩), hyS⟩
  have hcT : c ∩ (q b).sutures = {d 1, d (-1)} := by
    refine (eq_of_subset_of_ncard_le ?_ ?_ hfin).symm
    · exact fun w hw => ⟨hγc (hends.superset hw).1, hST (hSmem w hw)⟩
    · rw [hx, hk, ncard_pair fun e => ?_]
      have := hd.injOn (by simp) (by simp) e
      norm_num at this
  have hcS : c ∩ (q b).sutures ⊆ S := hcT ▸ hSmem
  have hy0 : d 1 ∈ c ∩ (q b).sutures := hcT.symm.subset (Or.inl rfl)
  set C := connectedComponentIn (q b).sutures (d 1)
  have hSC : S ⊆ C := hSc.subset_connectedComponentIn (hSmem _ (Or.inl rfl)) hST
  have hxball : f z₀ ∈ f '' ball 0 1 := by
    refine mem_image_of_mem f (mem_ball_zero_iff.2 (lt_of_le_of_ne
      (mem_closedBall_zero_iff.1 hz₀) fun hn => ?_))
    exact (hSseam (hcS ⟨hfc ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hn), hxS⟩)).2 hxp
  have hxC : f z₀ ∈ C := by
    by_contra hxC
    have hC : connectedComponentIn (q b).sutures (f z₀) ⊆ f '' ball 0 1 := by
      refine (hf.subset_or_disjoint_of_disjoint_rim hZ hfX isPreconnected_connectedComponentIn
        (hcomp _) ?_).resolve_right fun hd =>
          disjoint_left.1 hd (mem_connectedComponentIn hxS) (mem_image_of_mem f hz₀)
      rw [hfc]
      refine disjoint_left.2 fun w hw hwc => hxC ?_
      have hwC := hSC (hcS ⟨hwc, connectedComponentIn_subset _ _ hw⟩)
      rw [show C = _ from connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hxS
    obtain ⟨-, hKS, -⟩ := h.suture_of_disc b f hf hfm _ hxS
      (hC.trans (image_mono ball_subset_closedBall))
    rw [← connectedComponentIn_eq (hK _ (mem_image_of_mem f hz₀))] at hKS
    have hmem : d 1 ∈ connectedComponentIn (q b).sutures (f z₀) :=
      hKS ▸ ⟨hK _ (hcD hy0.1), hy0.2⟩
    refine hxC ?_
    show f z₀ ∈ connectedComponentIn _ _
    rw [← connectedComponentIn_eq hmem]
    exact mem_connectedComponentIn hxS
  -- the rest of the suture is inside
  obtain ⟨γc, hγi, hγr⟩ := h.sutures_circle b (d 1) hy0.2
  have hA : IsPreconnected (C \ S) := by
    have hemb := (γc.continuous.isClosedEmbedding hγi).isEmbedding
    have hpre : γc '' (γc ⁻¹' S) = S := by
      rw [image_preimage_eq_inter_range, hγr, inter_eq_left.2 hSC]
    have h1 : IsPreconnected (γc ⁻¹' S) :=
      hemb.isInducing.isPreconnected_image.1 (hpre.symm ▸ hSc)
    have h2 : IsClosed (γc ⁻¹' S) := by
      refine IsClosed.preimage γc.continuous (IsCompact.isClosed ?_)
      refine IsCompact.image_of_continuousOn ?_ (hd.continuousOn.mono fun w hw =>
        mem_closedBall_zero_iff.2 hw.1.le)
      exact (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le Complex.continuous_im continuous_const))
        fun w hw => mem_sphere_zero_iff_norm.2 hw.1
    have h3 := (Circle.isPreconnected_compl h2 h1).image γc γc.continuous.continuousOn
    rwa [← preimage_compl, image_preimage_eq_inter_range, hγr, ← sdiff_eq_compl_inter] at h3
  have hAball : C \ S ⊆ f '' ball 0 1 := by
    refine (hf.subset_or_disjoint_of_disjoint_rim hZ hfX hA
      (sdiff_subset.trans (hcomp _)) ?_).resolve_right fun hdis =>
        disjoint_left.1 hdis ⟨hxC, fun hxS' => (hSseam hxS').2 hxp⟩ (mem_image_of_mem f hz₀)
    rw [hfc]
    exact disjoint_left.2 fun w hw hwc =>
      hw.2 (hcS ⟨hwc, connectedComponentIn_subset _ _ hw.1⟩)
  have hin : ∀ z ∈ C, z ∈ p.edge → z ∈ p.sutures → z ∈ f '' ball 0 1 := fun z hz _ hzp =>
    hAball ⟨hz, fun hzS => (hSseam hzS).2 hzp⟩
  have hyK := hK _ (hcD hy0.1)
  -- the inside of the disc of the chord misses the curve
  have hdX : MapsTo d (closedBall 0 1) (q b).edge := fun w hw => h.sheet_subset_edge b (hdm hw)
  have hdF : MapsTo d (closedBall 0 1) ((q b).edge \ (q b).filled) := fun w hw => by
    refine ⟨hdX hw, fun hF => ?_⟩
    have he : d w ∈ p.edge := (h.sutures_subset b (h.filled_subset b hF)).1
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · exact h.notMem_edge_of_mem_ball hd hdm hlt he
    · have hwS : w = 1 ∨ w = -1 ∨ w.im ≤ 0 := by
        rcases le_total w.im 0 with h' | h'
        · exact Or.inr (Or.inr h')
        · have hwγ : d w ∈ γ ∩ p.edge := ⟨hup ▸ mem_image_of_mem d ⟨heq, h'⟩, he⟩
          rcases hends.subset hwγ with e | e
          exacts [Or.inl (hd.injOn hw (by simp) e), Or.inr (Or.inl (hd.injOn hw (by simp) e))]
      have hw' : ‖w‖ = 1 ∧ w.im ≤ 0 := ⟨heq, by rcases hwS with rfl | rfl | h' <;> simp [*]⟩
      refine (hlo hw').2 ?_
      cases b
      exacts [Or.inl (Or.inr hF), Or.inr hF]
  have hdc : Disjoint (d '' ball 0 1) c := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hwc
    have hwn := mem_ball_zero_iff.1 hw
    have hws : d w ∈ sheet q ∩ L :=
      ⟨hdm (ball_subset_closedBall hw), (Pattern.subset_of_mem_curves L hc hwc).2⟩
    set δ := connectedComponentIn (sheet q ∩ L) (d w)
    have hwδ := mem_connectedComponentIn hws
    have hδc : δ ⊆ c := by
      obtain ⟨u, hu, rfl⟩ := hc
      rw [connectedComponentIn_eq hwc]
      exact connectedComponentIn_mono _ (inter_subset_inter_left _ (h.sheet_subset_edge b))
    have hne : Disjoint δ γ := disjoint_left.2 fun z hzδ hzγ => by
      obtain ⟨u, -, rfl⟩ := hγs
      have : d w ∈ connectedComponentIn (sheet q ∩ L) u := by
        rw [connectedComponentIn_eq hzγ, ← connectedComponentIn_eq hzδ]
        exact hwδ
      obtain ⟨v, hv, e⟩ := hup.symm.subset this
      rw [hd.injOn (mem_closedBall_zero_iff.2 hv.1.le) (ball_subset_closedBall hw) e] at hv
      exact hwn.ne hv.1
    rcases h.sheet_arc_or_circle _ hws with ⟨η, -, hη, hηe⟩ | ⟨η, hηc, hηi, hη, hηe⟩
    · have hdis : Disjoint δ p.edge := disjoint_left.2 fun z hz hze => by
        obtain ⟨t, rfl⟩ := hη.symm.subset hz
        exact hηe t hze
      obtain ⟨c', ⟨-, -, -, he'⟩, huniq⟩ := h.exists_curve_superset ⟨_, hws, rfl⟩ b
      have hcl : ¬ p.IsClean L c := fun hcl =>
        disjoint_left.1 (h.disjoint_sheet_of_isClean hcl).1 hwc hws.1
      have hδeq : c = δ := (huniq c ⟨hc, hδc, hcl, fun _ => ?_⟩).trans (he' hdis)
      · exact disjoint_left.1 hne (hδeq ▸ hy0.1) (hup ▸ mem_image_of_mem d ⟨by simp, by simp⟩)
      · by_contra hne'
        obtain ⟨c'', hc'', -⟩ := h.exists_curve_superset ⟨_, hws, rfl⟩ b
        obtain ⟨u, hu, rfl⟩ := hc
        obtain ⟨⟨u', hu', rfl⟩, hsub'', -, heq''⟩ := hc''
        exact hne' (((connectedComponentIn_eq hwc).trans
          (connectedComponentIn_eq (hsub'' hwδ)).symm).trans (heq'' hdis))
    · -- an arc inside would end on the segment
      have hsub : η '' Icc 0 1 ⊆ d '' closedBall 0 1 := by
        have hAo : η '' Ioo 0 1 ⊆ d '' ball 0 1 := by
          refine (hd.subset_or_disjoint_of_disjoint_rim hZ hdX
            (isPreconnected_Ioo.image η (hηc.mono Ioo_subset_Icc_self))
            (fun z hz => h.sheet_subset_edge b
              (connectedComponentIn_subset _ _ (hη ▸ image_mono Ioo_subset_Icc_self hz)).1)
            ?_).resolve_right fun hdis => ?_
          · rw [disjoint_left]
            rintro _ ⟨t, ht, rfl⟩ ⟨v, hv, e⟩
            have htI := Ioo_subset_Icc_self ht
            rcases le_total 0 v.im with h' | h'
            · exact disjoint_left.1 hne (hη ▸ mem_image_of_mem η htI)
                (hup ▸ ⟨v, ⟨mem_sphere_zero_iff_norm.1 hv, h'⟩, e⟩)
            · have := (hηe t htI).1 (e ▸ (hlo ⟨mem_sphere_zero_iff_norm.1 hv, h'⟩).1.1)
              rcases this with rfl | rfl
              exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
          · obtain ⟨t, htI, e⟩ := hη.symm.subset hwδ
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc htI with rfl | rfl | ht
            · exact h.notMem_edge_of_mem_ball hd hdm hwn (e ▸ (hηe 0 htI).2 (Or.inl rfl))
            · exact h.notMem_edge_of_mem_ball hd hdm hwn (e ▸ (hηe 1 htI).2 (Or.inr rfl))
            · exact disjoint_left.1 hdis ⟨t, ht, e⟩
                (image_mono ball_subset_closedBall (mem_image_of_mem d hw))
        have hcl : ContinuousOn η (closure (Ioo (0 : ℝ) 1)) := by rwa [closure_Ioo zero_ne_one]
        have := hcl.image_closure.trans
          (closure_minimal (hAo.trans (image_mono ball_subset_closedBall))
            hd.isCompact_image.isClosed)
        rwa [closure_Ioo zero_ne_one] at this
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      obtain ⟨v, hv, e⟩ := hsub (mem_image_of_mem η h0)
      have he : d v ∈ p.edge := e ▸ (hηe 0 h0).2 (Or.inl rfl)
      have hv1 : ‖v‖ = 1 := (mem_closedBall_zero_iff.1 hv).lt_or_eq.resolve_left fun hlt =>
        h.notMem_edge_of_mem_ball hd hdm hlt he
      have hη0 : η 0 ∈ δ := hη.subset (mem_image_of_mem η h0)
      rcases le_total 0 v.im with h' | h'
      · exact disjoint_left.1 hne hη0 (hup ▸ ⟨v, ⟨hv1, h'⟩, e⟩)
      · have hv0 : η 0 ∈ c ∩ (q b).sutures := ⟨hδc hη0, e ▸ hST ⟨v, ⟨hv1, h'⟩, rfl⟩⟩
        exact disjoint_left.1 hne hη0 (hends.superset (hcT.subset hv0)).1
  have hball : IsPreconnected (d '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image d (hd.continuousOn.mono ball_subset_closedBall)
  rcases hf.subset_or_disjoint_of_disjoint_rim hZ hfX hball
    ((image_mono ball_subset_closedBall).trans hdX.image_subset) (by rwa [hfc]) with hio | hio
  · -- the chord's disc is inside
    have hSD : S ⊆ f '' closedBall 0 1 := by
      rintro _ ⟨w, hw, rfl⟩
      exact closure_minimal (hio.trans (image_mono ball_subset_closedBall))
        hf.isCompact_image.isClosed (hd.mem_closure_image_ball hw.1.le)
    exact h.exists_disc_of_component hf hfm hf hfm hy0.2 hyK
      (fun z hz => (em (z ∈ S)).elim (fun hzS => hSD hzS)
        fun hzS => image_mono ball_subset_closedBall (hAball ⟨hz, hzS⟩)) hin
  · -- the two discs form a larger one
    have hinter : f '' closedBall 0 1 ∩ d '' closedBall 0 1 ⊆
        d '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
      rintro _ ⟨hwf, w, hw, rfl⟩
      have hw1 : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).lt_or_eq.resolve_left fun hlt =>
        disjoint_left.1 hio (mem_image_of_mem d (mem_ball_zero_iff.2 hlt)) hwf
      rcases le_total 0 w.im with h' | h'
      · exact mem_image_of_mem d ⟨hw1, h'⟩
      by_cases hwc : d w ∈ c
      · have := hends.superset (hcT.subset ⟨hwc, hST ⟨w, ⟨hw1, h'⟩, rfl⟩⟩)
        exact hup.symm.subset this.1
      exfalso
      have hpc : IsPreconnected (d '' (ball 0 1 ∪ {w})) :=
        ((convex_ball (0 : ℂ) 1).isPreconnected.subset_closure subset_union_left (by
          rw [closure_ball _ one_ne_zero]
          exact union_subset ball_subset_closedBall (singleton_subset_iff.2 hw))).image d
          (hd.continuousOn.mono (union_subset ball_subset_closedBall (singleton_subset_iff.2 hw)))
      rcases hf.subset_or_disjoint_of_disjoint_rim hZ hfX hpc
        ((image_mono (union_subset ball_subset_closedBall (singleton_subset_iff.2 hw))).trans
          hdX.image_subset)
        (by
          rw [hfc, image_union, image_singleton, disjoint_union_left, disjoint_singleton_left]
          exact ⟨hdc, hwc⟩) with h1 | h1
      · exact disjoint_left.1 hio (mem_image_of_mem d (mem_ball_self zero_lt_one))
          (image_mono ball_subset_closedBall (h1 ⟨0, Or.inl (mem_ball_self zero_lt_one), rfl⟩))
      · exact disjoint_left.1 h1 ⟨w, Or.inr rfl, rfl⟩ hwf
    obtain ⟨u, hu, hu', -⟩ := hf.exists_union hd (hup.symm ▸ hfc.symm ▸ hγc) hinter
    have hum : MapsTo u (closedBall 0 1) ((q b).edge \ (q b).filled) := by
      rw [mapsTo_iff_image_subset, hu']
      exact union_subset hfm.image_subset hdF.image_subset
    refine h.exists_disc_of_component hf hfm hu hum hy0.2 hyK (fun z hz => ?_) hin
    rw [hu']
    by_cases hzS : z ∈ S
    · obtain ⟨v, hv, rfl⟩ := hzS
      exact Or.inr (mem_image_of_mem d (mem_closedBall_zero_iff.2 hv.1.le))
    · exact Or.inl (image_mono ball_subset_closedBall (hAball ⟨hz, hzS⟩))

end Canon.Sutured.IsCutLevel

end
