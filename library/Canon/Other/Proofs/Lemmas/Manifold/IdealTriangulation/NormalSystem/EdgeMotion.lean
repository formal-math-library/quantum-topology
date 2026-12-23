import Canon.Other.Proofs.Lemmas.Analysis.HorizontalMoves
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.Basic

/-!
# Moving normal curve systems to agree near the edges

Two normal curve systems that cross every edge equally often are made equal near the edges by a
motion of the surface that keeps every cell: along each edge the crossings slide to those of the
other system in their order, each between its first and last place.

## Main result

* `Canon.IdealTriangulation.IsNormalSystem.exists_motion_edges`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {X X' : Set S.punctured}

namespace IsNormalSystem

/-- A normal system meets an edge at finitely many places of the axis of a chart along it, as
many as it meets the edge. -/
lemma exists_places (h : T.IsNormalSystem X) {e : Fin T.numEdges} (E : T.EdgeChart e) :
    ∃ P : Finset ℝ, (∀ x, x ∈ P ↔ E.toFun (x, 0) ∈ X) ∧
      P.card = (Subtype.val '' X ∩ (T.edge e).inner).ncard := by
  classical
  set A : Set ℝ := {x | E.toFun (x, 0) ∈ X}
  set j : ℝ → S.carrier := fun x => (E.toFun (x, 0) : S.carrier)
  have hj : InjOn j A := fun x _ y _ e =>
    (Prod.ext_iff.1 (E.injOn (E.axis_mem x) (E.axis_mem y) (Subtype.ext e))).1
  have himg : j '' A = Subtype.val '' X ∩ (T.edge e).inner := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨_, hx, rfl⟩, E.toFun_axis_mem_inner x⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hye⟩
      obtain ⟨x, rfl⟩ := E.exists_axis hye
      exact ⟨x, hy, rfl⟩
  have hA : A.Finite := Finite.of_finite_image (himg ▸ h.finite_inter e) hj
  refine ⟨hA.toFinset, fun x => hA.mem_toFinset, ?_⟩
  rw [← himg, hj.ncard_image, ncard_eq_toFinset_card A hA]

/-- One edge: the crossings slide along the edge to those of the other system. -/
lemma exists_motion_edge (h : T.IsNormalSystem X) (h' : T.IsNormalSystem X')
    {e : Fin T.numEdges} (E : T.EdgeChart e)
    (hcount : (Subtype.val '' X ∩ (T.edge e).inner).ncard =
      (Subtype.val '' X' ∩ (T.edge e).inner).ncard) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s, T.PreservesCells (Φ s)) ∧
      (∀ s (x : S.punctured), (x : S.carrier) ∉ T.edgeStar e → Φ s x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ (T.edge e).inner →
        ∀ᶠ y in 𝓝 x, (Φ 1 y ∈ X' ↔ y ∈ X)) ∧
      ∀ x ∈ X, (x : S.carrier) ∈ (T.edge e).inner → ∀ I : Set S.carrier, IsPreconnected I →
        I ⊆ (T.edge e).inner → (x : S.carrier) ∈ I → (Φ 1 x : S.carrier) ∈ I →
          ∀ s, (Φ s x : S.carrier) ∈ I := by
  classical
  obtain ⟨P, hP, hPc⟩ := h.exists_places E
  obtain ⟨P', hP', hPc'⟩ := h'.exists_places E
  have hcard : P'.card = P.card := by omega
  set a := P.orderEmbOfFin rfl
  set a' := P'.orderEmbOfFin hcard
  have ha : ∀ i, E.toFun (a i, 0) ∈ X := fun i => (hP _).1 (P.orderEmbOfFin_mem rfl i)
  have ha' : ∀ i, E.toFun (a' i, 0) ∈ X' := fun i => (hP' _).1 (P'.orderEmbOfFin_mem hcard i)
  choose g W hW hW0 hg hg0 hgraph using fun i => h.exists_graph e E (a i) (ha i)
  choose g' W' hW' hW0' hg' hg0' hgraph' using fun i => h'.exists_graph e E (a' i) (ha' i)
  set V : Set ℝ := (⋂ i, W i) ∩ ⋂ i, W' i
  obtain ⟨φ, C, hφ, hC, hCsub, hfix, h0, hbij, hpos, hev, hbetween⟩ :=
    exists_horizontal_move E.isClosed_heights E.zero_mem_heights (g := g) (g' := g') (W := V)
      ((isOpen_iInter_of_finite hW).inter (isOpen_iInter_of_finite hW'))
      ⟨mem_iInter.2 hW0, mem_iInter.2 hW0'⟩
      (fun i => (hg i).mono fun y hy => mem_iInter.1 hy.2.1 i)
      (fun i => (hg' i).mono fun y hy => mem_iInter.1 hy.2.2 i)
      (show StrictMono fun i => g i 0 by simpa only [hg0] using a.strictMono)
      (show StrictMono fun i => g' i 0 by simpa only [hg0'] using a'.strictMono) one_pos
  have hCd : C ⊆ univ ×ˢ E.heights := fun z hz => ⟨trivial, (hCsub hz).2.1⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦE, hΦout⟩ := E.exists_motion φ C hφ hC hfix hCd h0 hbij hpos
  have hmem : ∀ {x : S.punctured}, (x : S.carrier) ∉ T.edgeStar e → x ∉ E.toFun '' C := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hx (E.toFun_mem_edgeStar (hCd hz))
  have hmove : ∀ i, φ 1 (a i, 0) = a' i := fun i => by
    have := hev.self_of_nhdsWithin E.zero_mem_heights i
    rwa [hg0, hg0'] at this
  refine ⟨Φ, hΦ, hΦ0, fun s => ⟨fun x e' hx => ?_, fun x f hx => ?_, fun x q hx => ?_⟩,
    fun s x hx => hΦout s x (hmem hx), fun x hx => ?_, fun x hxX hx I hI hIe hxI h1I s => ?_⟩
  · by_cases hxC : x ∈ E.toFun '' C
    · obtain ⟨z, hz, rfl⟩ := hxC
      obtain rfl : e' = e := by_contra fun hne =>
        disjoint_left.1 (T.edgeStar_disjoint hne) (.inl hx) (E.toFun_mem_edgeStar (hCd hz))
      rw [hΦE s z (hCd hz)]
      exact (E.toFun_mem_inner_iff (z := (φ s z, z.2)) ⟨trivial, (hCd hz).2⟩).2
        ((E.toFun_mem_inner_iff (hCd hz)).1 hx :)
    · rwa [hΦout s x hxC]
  · by_cases hxC : x ∈ E.toFun '' C
    · obtain ⟨z, hz, rfl⟩ := hxC
      obtain ⟨p, hp, hps, hpm⟩ := E.exists_side_of_ne_zero (hCd hz) fun h0' =>
        disjoint_left.1 (T.edge_face_disjoint e f) ((E.toFun_mem_inner_iff (hCd hz)).2 h0') hx
      obtain ⟨w, hw, hwe⟩ := hpm
      obtain rfl : p.1 = f := by_contra fun hne =>
        disjoint_left.1 (T.face_disjoint hne) ⟨w, hw.1, hwe⟩ hx
      rw [hΦE s z (hCd hz)]
      exact image_mono (fun v hv => hv.1) (E.toFun_mem_sector hp hps)
    · rwa [hΦout s x hxC]
  · by_cases hxC : x ∈ E.toFun '' C
    · obtain ⟨z, hz, rfl⟩ := hxC
      obtain ⟨hq, hqs⟩ := E.side_of_mem_sector (hCd hz) hx
      rw [hΦE s z (hCd hz)]
      exact E.toFun_mem_sector hq hqs
    · rwa [hΦout s x hxC]
  · -- near a point of the edge
    obtain ⟨b, rfl⟩ := E.exists_axis hx
    rw [E.eventually_nhds_iff (E.axis_mem b)]
    have hcont : Tendsto (fun z : ℝ × ℝ => (φ 1 z, z.2)) (𝓝[univ ×ˢ E.heights] (b, 0))
        (𝓝[univ ×ˢ E.heights] (φ 1 (b, 0), 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
        ⟨trivial, hz.2⟩⟩
      exact (((hφ.comp (contDiff_prodMk_right (1 : ℝ)).contDiffOn fun z hz =>
        ⟨trivial, hz⟩).continuousOn (b, 0) (E.axis_mem b)).prodMk continuous_snd.continuousWithinAt)
    have hto : ∀ z ∈ univ ×ˢ E.heights, Φ 1 (E.toFun z) = E.toFun (φ 1 z, z.2) := hΦE 1
    by_cases hb : b ∈ P
    · obtain ⟨i, rfl⟩ : b ∈ range a := by rwa [Finset.range_orderEmbOfFin]
      have hy : Tendsto Prod.snd (𝓝[univ ×ˢ E.heights] (a i, (0 : ℝ))) (𝓝[E.heights] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_snd.continuousWithinAt.tendsto,
          eventually_nhdsWithin_of_forall fun z hz => hz.2⟩
      rw [hmove i] at hcont
      filter_upwards [hgraph i, hcont.eventually (hgraph' i), hy.eventually hev,
        self_mem_nhdsWithin] with z hz hz' hzev hzd
      rw [hto z hzd, hz', hz, ← hzev i]
      exact ⟨fun hh => (hbij 1 z.2 hzd.2).1 hh, fun hh => by rw [← hh]⟩
    · have hb' : E.toFun (φ 1 (b, 0), 0) ∉ X' := fun hm => by
        obtain ⟨i, hi⟩ : φ 1 (b, 0) ∈ range a' := by
          rw [Finset.range_orderEmbOfFin]
          exact (hP' _).2 hm
        rw [← hmove i] at hi
        exact hb ((hbij 1 0 E.zero_mem_heights).1 hi ▸ P.orderEmbOfFin_mem rfl i)
      have h1 : ∀ᶠ z in 𝓝[univ ×ˢ E.heights] (b, 0), E.toFun z ∉ X :=
        (E.eventually_nhds_iff (P := fun y => y ∉ X) (E.axis_mem b)).1
          (h.isCompact.isClosed.isOpen_compl.mem_nhds fun hm => hb ((hP _).2 hm))
      have h2 := hcont.eventually <| (E.eventually_nhds_iff (P := fun y => y ∉ X')
        (z := (φ 1 (b, 0), 0)) (E.axis_mem _)).1 (h'.isCompact.isClosed.isOpen_compl.mem_nhds hb')
      filter_upwards [h1, h2, self_mem_nhdsWithin] with z hz hz' hzd
      rw [hto z hzd]
      exact iff_of_false hz' hz
  · -- between the first and last place
    obtain ⟨b, rfl⟩ := E.exists_axis hx
    obtain ⟨i, rfl⟩ : b ∈ range a := by
      rw [Finset.range_orderEmbOfFin]
      exact (hP b).2 hxX
    have hIp : I ⊆ range (Subtype.val : S.punctured → S.carrier) := fun y hy => by
      obtain ⟨t, ht, rfl⟩ := hIe hy
      exact ⟨⟨_, (T.edge e).notMem_marked t ht⟩, rfl⟩
    have hpre : IsPreconnected ((fun y => (E.coord y).1) '' (Subtype.val ⁻¹' I)) := by
      refine IsPreconnected.image (IsInducing.subtypeVal.isPreconnected_image.1
        ((congrArg IsPreconnected (image_preimage_eq_of_subset hIp)).mpr hI)) _ fun y hy => ?_
      obtain ⟨c, rfl⟩ := E.exists_axis (hIe hy)
      exact (continuous_fst.continuousAt.comp
        (E.contMDiffAt_coord _ (E.axis_mem c)).continuousAt).continuousWithinAt
    have hin : ∀ c, (E.toFun (c, 0) : S.carrier) ∈ I →
        c ∈ (fun y => (E.coord y).1) '' (Subtype.val ⁻¹' I) := fun c hc =>
      ⟨_, hc, congrArg Prod.fst (E.coord_toFun (E.axis_mem c))⟩
    rw [hΦE 1 _ (E.axis_mem _), hmove i] at h1I
    have hs := hbetween s i
    rw [hg0, hg0'] at hs
    obtain ⟨y, hy, hye⟩ := hpre.ordConnected.uIcc_subset (hin _ hxI) (hin _ h1I) hs
    rw [hΦE s _ (E.axis_mem _)]
    obtain ⟨c, rfl⟩ := E.exists_axis (hIe hy)
    rw [show c = φ s (a i, 0) from (congrArg Prod.fst (E.coord_toFun (E.axis_mem c))).symm.trans
      hye] at hy
    exact hy

/-- Two normal systems that cross every edge equally often are made equal near the edges by a
motion that keeps the cells, each crossing staying between its first and last place. -/
theorem exists_motion_edges (h : T.IsNormalSystem X) (h' : T.IsNormalSystem X')
    (hcount : ∀ e, (Subtype.val '' X ∩ (T.edge e).inner).ncard =
      (Subtype.val '' X' ∩ (T.edge e).inner).ncard) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s, T.PreservesCells (Φ s)) ∧
      ∀ e, (∀ x : S.punctured, (x : S.carrier) ∈ (T.edge e).inner →
          ∀ᶠ y in 𝓝 x, (Φ 1 y ∈ X' ↔ y ∈ X)) ∧
        ∀ x ∈ X, (x : S.carrier) ∈ (T.edge e).inner → ∀ I : Set S.carrier, IsPreconnected I →
          I ⊆ (T.edge e).inner → (x : S.carrier) ∈ I → (Φ 1 x : S.carrier) ∈ I →
            ∀ s, (Φ s x : S.carrier) ∈ I := by
  classical
  suffices key : ∀ F : Finset (Fin T.numEdges),
      ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
        (∀ x, Φ 0 x = x) ∧ (∀ s, T.PreservesCells (Φ s)) ∧
        (∀ s e, e ∉ F → ∀ x : S.punctured, (x : S.carrier) ∈ T.edgeStar e → Φ s x = x) ∧
        ∀ e ∈ F, (∀ x : S.punctured, (x : S.carrier) ∈ (T.edge e).inner →
            ∀ᶠ y in 𝓝 x, (Φ 1 y ∈ X' ↔ y ∈ X)) ∧
          ∀ x ∈ X, (x : S.carrier) ∈ (T.edge e).inner → ∀ I : Set S.carrier, IsPreconnected I →
            I ⊆ (T.edge e).inner → (x : S.carrier) ∈ I → (Φ 1 x : S.carrier) ∈ I →
              ∀ s, (Φ s x : S.carrier) ∈ I by
    obtain ⟨Φ, h1, h2, h3, -, h5⟩ := key Finset.univ
    exact ⟨Φ, h1, h2, h3, fun e => h5 e (Finset.mem_univ e)⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun x => rfl,
      fun s => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, fun _ _ _ _ _ => rfl,
      fun e he => absurd he (Finset.notMem_empty e)⟩
  | insert e F he ih =>
    obtain ⟨Φ, hΦ, hΦ0, hΦc, hΦfix, hΦe⟩ := ih
    obtain ⟨E⟩ := T.exists_edgeChart e
    obtain ⟨Ψ, hΨ, hΨ0, hΨc, hΨfix, hΨe, hΨb⟩ := h.exists_motion_edge h' E (hcount e)
    have hcomp : ∀ s x, (Φ s).trans (Ψ s) x = Ψ s (Φ s x) := fun s x => rfl
    -- on a star only one of the two moves
    have hstar : ∀ e' ≠ e, ∀ x : S.punctured, (x : S.carrier) ∈ T.edgeStar e' → ∀ s,
        Ψ s x = x := fun e' hne x hx s =>
      hΨfix s x ((T.edgeStar_disjoint hne).notMem_of_mem_left hx)
    have hnhds : ∀ e', ∀ x : S.punctured, (x : S.carrier) ∈ (T.edge e').inner →
        ∀ᶠ y : S.punctured in 𝓝 x, (y : S.carrier) ∈ T.edgeStar e' := fun e' x hx =>
      continuous_subtype_val.continuousAt.eventually
        ((T.isOpen_edgeStar e').mem_nhds (.inl hx))
    refine ⟨fun s => (Φ s).trans (Ψ s), hΨ.comp (contMDiff_fst.prodMk hΦ), fun x => by
      rw [hcomp, hΦ0, hΨ0], fun s => (hΨc s).comp (hΦc s), fun s e' he' x hx => ?_,
      fun e' he' => ?_⟩
    · rw [Finset.mem_insert, not_or] at he'
      rw [hcomp, hΦfix s e' he'.2 x hx, hstar e' he'.1 x hx]
    rcases Finset.mem_insert.1 he' with rfl | he'F
    · refine ⟨fun x hx => ?_, fun x hxX hx I hI hIe hxI h1I s => ?_⟩
      · filter_upwards [hΨe x hx, hnhds _ x hx] with y hy hys
        rw [hcomp, hΦfix 1 _ he y hys]
        exact hy
      · rw [hcomp, hΦfix s _ he x (.inl hx)]
        refine hΨb x hxX hx I hI hIe hxI ?_ s
        rwa [hcomp, hΦfix 1 _ he x (.inl hx)] at h1I
    · have hne : e' ≠ e := fun hh => he (hh ▸ he'F)
      refine ⟨fun x hx => ?_, fun x hxX hx I hI hIe hxI h1I s => ?_⟩
      · have hΦ1x : (Φ 1 x : S.carrier) ∈ (T.edge e').inner := (hΦc 1).inner x e' hx
        filter_upwards [(hΦe e' he'F).1 x hx,
          (Φ 1).continuous.continuousAt.eventually (hnhds e' _ hΦ1x)] with y hy hys
        rw [hcomp, hstar e' hne _ hys]
        exact hy
      · have hfix : ∀ s, Ψ s (Φ s x) = Φ s x := fun s =>
          hstar e' hne _ (.inl ((hΦc s).inner x e' hx)) s
        rw [hcomp, hfix]
        rw [hcomp, hfix] at h1I
        exact (hΦe e' he'F).2 x hxX hx I hI hIe hxI h1I s

end IsNormalSystem

end Canon.IdealTriangulation

end
