import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Components
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Step
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Keep

/-!
# Putting a frame in position

If every transversal frame that is not in position can be rerouted at a piece that crosses no new
suture, then rerouting ends, as each step loses arcs of the sheet, and it ends in position. What a
screen keeps is never touched, and nothing new reaches a core beside it or on a suture. At an
incompressible sheet in a taut piece with taut children such reroutings exist.

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_position_keeping_of_reroute`,
  `Canon.Sutured.Frame.IsTransversal.exists_position_keeping`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A frame agrees with itself. -/
theorem agreesNear_refl (F : Frame O P) (K : Set N) : F.AgreesNear F K :=
  ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ _ => .of_forall fun _ => Iff.rfl⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Agreement near a set is transitive. -/
theorem AgreesNear.trans {F' F'' : Frame O P} {K : Set N} (h : F.AgreesNear F' K)
    (h' : F'.AgreesNear F'' K) : F.AgreesNear F'' K := by
  obtain ⟨⟨e, he⟩, hK⟩ := h
  obtain ⟨⟨e', he'⟩, hK'⟩ := h'
  exact ⟨⟨e'.trans e, fun i => ⟨(he' i).1.trans (he _).1, (he' i).2.1.trans (he _).2.1,
    (he' i).2.2.trans (he _).2.2⟩⟩, fun z hz => ((hK z hz).and (hK' z hz)).mono
      fun y hy => hy.2.trans hy.1⟩

variable [T2Space N]

omit [T2Space N] in
/-- Along an arc that is open in the crossings, one side reaches a core all along. -/
theorem IsTransversal.mem_closure_body (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ) {T : Set N}
    (hT : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1})
    (harcs : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ T) {x q : N}
    (hq : q ∈ connectedComponentIn T x) (hqb : q ∈ closure (F.body T)) :
    x ∈ closure (F.body T) := by
  set A := connectedComponentIn T x
  have hxT : x ∈ T := connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  have hloc : ∀ p ∈ A ∩ closure (F.body T),
      ∀ᶠ p' in 𝓝 p, p' ∈ A → p' ∈ closure (F.body T) := by
    rintro p ⟨hpA, hpb⟩
    obtain ⟨hpd, hp1 : φ p = 1⟩ := hT (connectedComponentIn_subset _ _ hpA)
    set D := connectedComponentIn (discSet P F.core F.disc) p
    have hD : D ∈ F.discs := mem_image_of_mem _ hpd
    have hpD : p ∈ D := mem_connectedComponentIn hpd
    have hnear : ∀ᶠ z in 𝓝 p, z ∈ discSet P F.core F.disc → z ∈ D := by
      obtain ⟨W, hW, hpW, -, hconn, -⟩ := F.exists_disc_box hpd univ_mem
      filter_upwards [hW.mem_nhds hpW] with z hzW hz
      exact hconn.subset_connectedComponentIn (show p ∈ W ∩ _ from ⟨hpW, hpd⟩) inter_subset_right
        ⟨hzW, hz⟩
    have hre : ∀ᶠ z in 𝓝 p, 0 < (φ z).re :=
      continuousAt_const.eventually_lt
        (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt (by simp [hp1])
    have hsides := fun (s : ℝ) (hs : s ≠ 0) => exists_preconnected_side F hφ hD hpos.off_cores
      (fun y hy => hpos.transverse y (F.subset_discSet hD hy))
      (fun y hy => hpos.transverse_edge y (F.subset_discSet hD hy)) hpD hp1 hs
    choose! S hS hSsub hSev hSfr using hsides
    obtain ⟨z, ⟨⟨hzd, hzT⟩, i, hzi⟩, hzD, hzre, hzarc, hzS1, hzS2⟩ :=
      ((mem_closure_iff_frequently.1 hpb).and_eventually (hnear.and (hre.and
        ((harcs p (connectedComponentIn_subset _ _ hpA)).and
          ((hSev 1 one_ne_zero).and (hSev (-1) (by norm_num))))))).exists
    have hz0 : (φ z).im ≠ 0 := fun h =>
      hzT (hzarc hzd (hφ.eq_one_of_im_eq_zero hzd.1.1 h hzre.le))
    obtain ⟨s, hs, hzs⟩ : ∃ s : ℝ, s ≠ 0 ∧ z ∈ S s := hz0.lt_or_gt.elim
      (fun h => ⟨-1, by norm_num, hzS2 (hzD hzd) (by linarith)⟩)
      fun h => ⟨1, one_ne_zero, hzS1 (hzD hzd) (by linarith)⟩
    have hST : S s ⊆ discSet P F.core F.disc \ T := fun w hw =>
      ⟨F.subset_discSet hD (hSsub s hs hw).1, fun hwT => by
        have h : 0 < s * (φ w).im := (hSsub s hs hw).2
        simp [show φ w = 1 from (hT hwT).2] at h⟩
    have hbody : S s ⊆ F.body T := fun w hw => ⟨hST hw, i, by
      rwa [connectedComponentIn_eq ((hS s hs).subset_connectedComponentIn hw hST hzs)] at *⟩
    filter_upwards [eventually_eventually_nhds.2 (hSev s hs), hnear] with p' hp' hp'D hp'A
    obtain ⟨hp'd, hp'1 : φ p' = 1⟩ := hT (connectedComponentIn_subset _ _ hp'A)
    obtain ⟨S', -, -, -, hfr⟩ := exists_preconnected_side F hφ hD hpos.off_cores
      (fun y hy => hpos.transverse y (F.subset_discSet hD hy))
      (fun y hy => hpos.transverse_edge y (F.subset_discSet hD hy)) (hp'D hp'd) hp'1 hs
    exact closure_mono hbody (mem_closure_iff_frequently.2
      ((hfr.and_eventually hp').mono fun w hw => hw.2 hw.1.1 hw.1.2))
  by_contra hx
  obtain ⟨p, hp, hpU, hpb⟩ := (isPreconnected_connectedComponentIn (F := T) (x := x))
    {p | ∀ᶠ p' in 𝓝 p, p' ∈ A → p' ∈ closure (F.body T)} (closure (F.body T))ᶜ
    isOpen_setOfPred_eventually_nhds isClosed_closure.isOpen_compl
    (fun p hp => (em (p ∈ closure (F.body T))).imp (fun h => hloc p ⟨hp, h⟩) id)
    ⟨q, hq, hloc q ⟨hq, hqb⟩⟩ ⟨x, mem_connectedComponentIn hxT, hx⟩
  exact hpb (Eventually.self_of_nhds
    (hpU : ∀ᶠ p' in 𝓝 p, p' ∈ A → p' ∈ closure (F.body T)) hp)

variable [SigmaCompactSpace N]

/-- If frames that are not in position can be rerouted at pieces without crossings, a transversal
frame has a frame in position that keeps a given screen. -/
theorem IsTransversal.exists_position_keeping_of_reroute [SimplyConnectedSpace N]
    (hφ : P.IsSheet φ)
    (hstep : ∀ G : Frame O P, G.IsTransversal φ → ¬ G.IsPositioned φ →
      ∃ z b s D B H X, G.IsReroute b s D B H X ∧ (∀ x, φ x = 1 → b x = 0) ∧
        (∀ x ∈ H, φ x = 1) ∧ IsPreconnected (D \ B) ∧ z ∈ D \ B ∧
        z ∈ discSet P G.core G.disc ∩ P.openCut φ ∧
        (∀ i, Disjoint (G.openPiece φ z) {y | G.core i y = 0}) ∧
        (∃ᶠ δ in 𝓝[>] (0 : ℝ),
          ∀ y ∈ G.openPiece φ z, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0) ∧
        B ∩ H ⊆ closure (G.openPiece φ z))
    (hpos : F.IsTransversal φ) {K T : Set N} (hK : F.IsScreen φ K T) :
    ∃ F' : Frame O P, F'.IsPositioned φ ∧ F.AgreesNear F' K ∧
      Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
      (F'.leading = F.leading → F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
      (∀ x ∈ T, x ∈ closure (F'.body T)) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ F'.body T ∩ (P.sutures ∪ U) ⊆ F.body T := by
  suffices key : ∀ n (G : Frame O P), G.IsTransversal φ → F.AgreesNear G K →
      discSet P G.core G.disc ∩ φ ⁻¹' {1} ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} →
      Relation.ReflGen (LeadingLT O) G.leading F.leading →
      (G.leading = F.leading → G.IsNullOffBands φ → F.IsNullOffBands φ) →
      (∃ U, IsOpen U ∧ K ⊆ U ∧ G.body T ∩ (P.sutures ∪ U) ⊆ F.body T) →
      (connectedComponentIn (discSet P G.core G.disc ∩ φ ⁻¹' {1}) ''
        (discSet P G.core G.disc ∩ φ ⁻¹' {1})).ncard = n →
      ∃ F' : Frame O P, F'.IsPositioned φ ∧ F.AgreesNear F' K ∧
        Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
        (F'.leading = F.leading → F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
        ∃ U, IsOpen U ∧ K ⊆ U ∧ F'.body T ∩ (P.sutures ∪ U) ⊆ F.body T by
    obtain ⟨F', hF', hagree, h1, h2, h3⟩ := key _ F hpos (agreesNear_refl F K) Subset.rfl .refl
      (fun _ => id) ⟨univ, isOpen_univ, subset_univ _, inter_subset_left⟩ rfl
    refine ⟨F', hF', hagree, h1, h2, fun x hx => ?_, h3⟩
    -- each arc is seen from the body
    obtain ⟨hT', harcs'⟩ := hagree.arcs hK
    obtain ⟨⟨e, he⟩, hnear⟩ := hagree
    obtain ⟨y, hy, hyb⟩ := hK.visible x hx
    refine hF'.toIsTransversal.mem_closure_body hφ hT' harcs' hy (closure_mono ?_ hyb)
    rintro z ⟨⟨⟨hzK, hzd⟩, hzT⟩, i, c, hc, hc0⟩
    refine ⟨⟨(hnear z hzK).self_of_nhds.2 hzd, hzT⟩, e.symm i, c, ?_, ?_⟩
    · refine connectedComponentIn_mono z (fun w hw => ?_) hc
      exact ⟨(hnear w hw.1.1).self_of_nhds.2 hw.1.2, hw.2⟩
    · have := (Set.ext_iff.1 (he (e.symm i)).2.1 c)
      rw [e.apply_symm_apply] at this
      exact this.2 hc0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG hagree hZ hle hnull hU hn
  by_cases hGpos : G.IsPositioned φ
  · exact ⟨G, hGpos, hagree, hle, hnull, hU⟩
  obtain ⟨z, b, s, D, B, H, X, h, hb, hH, hD, hzD, hz, hfree, hcross, harc⟩ := hstep G hG hGpos
  have hDd := G.subset_discSet h.mem_discs
  obtain ⟨⟨e, he⟩, hnear⟩ := hagree
  -- the arcs at the piece are not kept
  have hnoarc : ∀ w ∈ B ∩ H, w ∉ K := by
    intro w hw hwK
    obtain ⟨δ, hδ, hcert, heq, hzδ⟩ := (hcross.and_eventually
      ((hK.certified G ⟨⟨e, he⟩, hnear⟩ hG).and ((hG.eventually_piece_eq hφ).and
        (Piece.eventually_cutHeight_nonneg hz.2)))).exists
    have hzS : z ∈ discSet P G.core G.disc ∩ {y | 0 ≤ P.cutHeight φ δ y} := ⟨hz.1, hzδ⟩
    have h2 := hcert z hzS (fun i => (hfree i).mono_left
      ((heq z hzS).le.trans inter_subset_left)) ⟨w, closure_mono
        (show G.openPiece φ z ⊆ connectedComponentIn (discSet P G.core G.disc \ φ ⁻¹' {1}) z from
          (G.isPreconnected_openPiece φ z).subset_connectedComponentIn (mem_openPiece hz)
            fun v hv => ⟨(G.openPiece_subset φ z hv).1,
              Piece.ne_one_of_mem_openCut (G.openPiece_subset φ z hv).2⟩) (harc hw),
        hwK, hDd (h.subset_disc hw.1)⟩
    rw [heq z hzS, show G.openPiece φ z ∩ {y | 0 ≤ P.cutHeight φ δ y} ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0} = ∅ from
      eq_empty_of_forall_notMem fun y hy => hδ y hy.1.1 hy.2.1 hy.2.2, ncard_empty] at h2
    exact absurd h2 (by norm_num)
  -- nor is anything else that moves
  have hdisc : ∀ y ∈ K, (y ∈ discSet P G.core G.disc ↔ y ∈ discSet P F.core F.disc) := fun y hy =>
    (hnear y hy).self_of_nhds
  have hKD : Disjoint K (D \ B ∪ H) := by
    refine disjoint_left.2 fun x hxK hx => ?_
    rcases hx with hxD | hxH
    · obtain ⟨i, c, hc, hc0⟩ := hK.core_reach x ⟨hxK, (hdisc x hxK).1 (hDd hxD.1)⟩
      set C := connectedComponentIn (K ∩ discSet P F.core F.disc) x
      have hCd : C ⊆ K ∩ discSet P G.core G.disc := fun w hw =>
        ⟨(connectedComponentIn_subset _ _ hw).1,
          (hdisc w (connectedComponentIn_subset _ _ hw).1).2 (connectedComponentIn_subset _ _ hw).2⟩
      have hxC : x ∈ C := mem_connectedComponentIn ⟨hxK, (hdisc x hxK).1 (hDd hxD.1)⟩
      have hCD : C ⊆ D := by
        rw [← G.eq_of_mem_discs h.mem_discs hxD.1]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC
          fun w hw => (hCd hw).2
      have hcB : c ∈ B := by
        by_contra hcB
        have hc' : G.core (e.symm i) c = 0 := by
          have := Set.ext_iff.1 (he (e.symm i)).2.1 c
          rw [e.apply_symm_apply] at this
          exact this.2 hc0
        exact (h.core_neg c (.inl ⟨hCD hc, hcB⟩) (e.symm i)).ne hc'
      let U := {v | ∀ᶠ w in 𝓝 v, w ∈ C → w ∈ B}
      have hmem : ∀ v ∈ C, v ∈ B → v ∈ U := fun v hv hvB =>
        (h.eventually_kept v ⟨hvB, fun hvH => hnoarc v ⟨hvB, hvH⟩ (hCd hv).1⟩).mono
          fun w hw hwC => hw (hCD hwC)
      obtain ⟨v, hv, hvU, hvB⟩ := (isPreconnected_connectedComponentIn : IsPreconnected C) U Bᶜ
        isOpen_setOfPred_eventually_nhds h.isClosed_kept.isOpen_compl
        (fun v hv => (em (v ∈ B)).imp (hmem v hv) id) ⟨c, hc, hmem c hc hcB⟩ ⟨x, hxC, hxD.2⟩
      exact hvB (Eventually.self_of_nhds (hvU : ∀ᶠ w in 𝓝 v, w ∈ C → w ∈ B) hv)
    · by_cases hxB : x ∈ B
      · exact hnoarc x ⟨hxB, hxH⟩ hxK
      have hxd : x ∉ discSet P F.core F.disc := fun hd =>
        hxB (h.inter_discSet ⟨hxH, (hdisc x hxK).2 hd⟩)
      obtain ⟨w, hwc, hwK, hwd⟩ := hK.guard x hxK (hH x hxH) hxd
      set A := connectedComponentIn (P.sheet φ \ discSet P F.core F.disc) x
      have hA : A ⊆ P.sheet φ \ discSet P G.core G.disc := fun v hv =>
        have hv' := connectedComponentIn_subset _ _ hv
        ⟨hv'.1, fun hvd => hv'.2 (hZ ⟨hvd, hv'.1.2⟩).1⟩
      have hAH : A ⊆ H := by
        intro v hv
        by_contra hvH
        let U := {v | ∀ᶠ w in 𝓝 v, w ∈ A → w ∈ H}
        have hmem : ∀ v ∈ A, v ∈ H → v ∈ U := fun v hv hvH =>
          (h.eventually_patches v ⟨hvH, fun hvB => (hA hv).2 (hDd (h.subset_disc hvB))⟩).mono
            fun w hw hwA => (hw (hA hwA).1.1).2 (hb w (hA hwA).1.2)
        obtain ⟨u, hu, huU, huH⟩ := (isPreconnected_connectedComponentIn : IsPreconnected A) U Hᶜ
          isOpen_setOfPred_eventually_nhds h.isCompact_patches.isClosed.isOpen_compl
          (fun u hu => (em (u ∈ H)).imp (hmem u hu) id)
          ⟨x, mem_connectedComponentIn ⟨⟨h.patches_subset hxH, hH x hxH⟩, hxd⟩,
            hmem x (mem_connectedComponentIn ⟨⟨h.patches_subset hxH, hH x hxH⟩, hxd⟩) hxH⟩
          ⟨v, hv, hvH⟩
        exact huH (Eventually.self_of_nhds (huU : ∀ᶠ w in 𝓝 u, w ∈ A → w ∈ H) hu)
      have hwH := closure_minimal hAH h.isCompact_patches.isClosed hwc
      exact hnoarc w ⟨h.inter_discSet ⟨hwH, (hdisc w hwK).2 hwd⟩, hwH⟩ hwK
  obtain ⟨hT', -⟩ := Frame.AgreesNear.arcs hK ⟨⟨e, he⟩, hnear⟩
  obtain ⟨G', ⟨e', he'⟩, hle', hnull', hG', hZ', hlt, hagree', V, hV, hKV, hbody⟩ :=
    h.exists_transversal hφ hG hb hH hK.isCompact hKD (fun y hy => (hK.screen_subset hy).1)
      hK.isClosed_screen hD (G.isPreconnected_openPiece φ z)
      (fun y hy => ⟨(G.openPiece_subset φ z hy).1, fun hyT =>
        Piece.ne_one_of_mem_openCut (G.openPiece_subset φ z hy).2 (hT' hyT).2⟩)
      (mem_openPiece hz) hzD harc
  have hlab : Finset.univ.val.map G.label = Finset.univ.val.map F.label := by
    rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (he i).2.2
  have hlab' : Finset.univ.val.map G'.label = Finset.univ.val.map G.label := by
    rw [← Finset.map_univ_equiv e', Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (he' i).2
  obtain ⟨hle'', heq''⟩ := leading_trans_of_label hlab hlab' hle hle'
  obtain ⟨U, hUo, hKU, hUb⟩ := hU
  refine ih _ (hn ▸ ncard_lt_ncard hlt (hG.finite_crossing_arcs hφ)) G' hG'
    (AgreesNear.trans ⟨⟨e, he⟩, hnear⟩ hagree') (hZ'.trans hZ) hle''
    (fun hl hnl => hnull (heq'' hl).2 (hnull' (heq'' hl).1 hnl))
    ⟨U ∩ V, hUo.inter hV, subset_inter hKU hKV, fun y hy => hUb ⟨hbody
      ⟨hy.1, hy.2.imp id And.right⟩, hy.2.imp id And.left⟩⟩ rfl

/-- **Position**: in a taut piece whose children are taut and keep sutures, a frame transversal to
an incompressible sheet can be put in position off a screen, with its leading labels no higher. -/
theorem IsTransversal.exists_position_keeping [SimplyConnectedSpace N]
    (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) (hN : IsOrientableManifold 3 N)
    (hm : P.MeetsEdge φ) (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    {K T : Set N} (hK : F.IsScreen φ K T) :
    ∃ F' : Frame O P, F'.IsPositioned φ ∧ F.AgreesNear F' K ∧
      Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
      (F'.leading = F.leading → F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
      (∀ x ∈ T, x ∈ closure (F'.body T)) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ F'.body T ∩ (P.sutures ∪ U) ⊆ F.body T :=
  IsTransversal.exists_position_keeping_of_reroute hφ
    (fun _ hG hn => hG.exists_reroute hφ hN hm hP hne hE hchild hinc hn) hpos hK

end Canon.Sutured.Frame

end
