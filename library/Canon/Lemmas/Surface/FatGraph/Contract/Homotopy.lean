/-
Deleting the letters of a collapsed edge does not change the blown up map up to homotopy.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Junctions

/-!
# The homotopy of deletion followed by insertion

A fat map is homotopic, on the blown up graphs, to the map with the letters of a collapsed edge
deleted followed by the insertion of the edge.  The tracks of the homotopy are the images of the
darts up to their first kept strands, continued to the head of the edge.

## Main definitions

* `Surface.FatGraph.FatMap.collapseTrack`: the track at the image of a vertex.

## Main results

* `Surface.FatGraph.FatMap.homotopic_collapseEdge`: the homotopy.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

/-- The path to the head is an edge path of the blown up graph. -/
theorem isWalk_toHead (he : G.IsCollapsibleEdge e) (a : G.Dart) :
    G.blowUp.IsWalk (.inl a) (G.toHead e a) (.inl (G.insertBase e a)) := by
  unfold toHead insertBase
  split_ifs with h
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    exact (isWalk_singleton (G := G.blowUp) (.inl e)).congr_start
      (blowUp_sameVertex_inl_pow he.notMem n).symm
  · exact isWalk_refl _

namespace FatMap

variable (g : FatMap K G) (he : G.IsCollapsibleEdge e) (hne : ∀ d, ∃ x ∈ g.word d, ¬ G.OnEdge e x)
  {qb : WalkMap (G.collapseEdge he).blowUp G.blowUp}

/-- The track of the homotopy at the image of the tail of a dart. -/
def collapseTrack (d : K.Dart) : List G.blowUp.Dart :=
  g.prefixWord d (g.keepStrand he (g.firstKept he hne d)).2 ++
    G.toHead e (g.keepStrand he (g.firstKept he hne d)).over

theorem collapseTrack_of_not_atEnds {d : K.Dart}
    (h : ¬ G.AtEnds e (g.keepStrand he (g.firstKept he hne d)).over) :
    g.collapseTrack he hne d = [] := by
  have h' : g.keepStrand he (g.firstKept he hne d) = g.first d :=
    (g.isJoined_leg he (g.firstKept he hne d) rfl).2.2 h
  rw [collapseTrack, toHead, if_neg fun k => h (Or.inl k), List.append_nil, h']
  exact g.prefixWord_zero d

theorem isWalk_collapseTrack (d : K.Dart) :
    G.blowUp.IsWalk (.inl (g.base d)) (g.collapseTrack he hne d)
      (.inl (G.insertBase e ((g.collapseEdge he hne).base d).1)) := by
  refine (g.isWalk_prefixWord d _ (g.keepStrand he (g.firstKept he hne d)).2.2).append ?_
  show G.blowUp.IsWalk (.inl (g.keepStrand he (g.firstKept he hne d)).over) _ _
  rw [← g.over_firstKept he hne d]
  exact isWalk_toHead he _

/-- A marked dart over the head, where the winding is cut. -/
theorem exists_cut (d₀ : K.Dart) : ∃ md : K.Dart, G.τ e ∈ G.marked →
    md ∈ K.marked ∧ G.AtEnds e (g.keepStrand he (g.firstKept he hne md)).over ∧
      G.SameVertex (G.τ e) (g.first md).over := by
  by_cases hm : G.τ e ∈ G.marked
  · obtain ⟨md, hmd, hv⟩ := g.exists_marked_over _ hm
    rw [← g.over_first] at hv
    exact ⟨md, fun _ => ⟨hmd,
      (g.isJoined_leg he (g.firstKept he hne md) rfl).1.1 (Or.inr hv.symm), hv.symm⟩⟩
  · exact ⟨d₀, fun h => absurd h hm⟩

theorem headLink_congr {x y : G.Dart} (hx : G.AtEnds e x) {k l : ℤ}
    (h : G.τ e ∈ G.marked → k = l) : G.headLink e x y k = G.headLink e x y l := by
  by_cases hm : G.τ e ∈ G.marked
  · rw [h hm]
  · rw [headLink_of_notMem hm hx, headLink_of_notMem hm hx]

/-- Junctions at the images of vertices. -/
theorem pathEquiv_wordImage_junction_first (hqw : qb.word = (collapseInsert he).blowUpWord)
    {r d : K.Dart} (hrd : K.SameVertex r d) (hr : r ∉ K.marked) :
    G.blowUp.PathEquiv
      (qb.wordImage ((g.collapseEdge he hne).junction (g.firstKept he hne r)
        (g.firstKept he hne d)))
      (G.blowUp.revWalk (g.collapseTrack he hne r) ++ g.junction (g.first r) (g.first d) ++
        g.collapseTrack he hne d) := by
  have hxy : (g.firstKept he hne r).SameVertex (g.firstKept he hne d) := Or.inl ⟨rfl, rfl, hrd⟩
  have hxu : ¬ (g.firstKept he hne r).IsMarked := fun h => hr h.2
  have hfu : ¬ (g.first r).IsMarked := fun h => hr h.2
  have hf : (g.first r).SameVertex (g.first d) := g.sameVertex_first hrd
  by_cases hn : G.AtEnds e (g.keepStrand he (g.firstKept he hne r)).over
  swap
  · obtain ⟨k₁, -, k₂⟩ := g.isJoined_leg he (g.firstKept he hne r) rfl
    obtain ⟨l₁, -, l₂⟩ := g.isJoined_leg he (g.firstKept he hne d) rfl
    have hn' : ¬ G.AtEnds e (g.keepStrand he (g.firstKept he hne d)).over := fun h =>
      hn (k₁.1 ((atEnds_congr (g.sameVertex_over hf)).2 (l₁.2 h)))
    rw [g.collapseTrack_of_not_atEnds he hne hn, g.collapseTrack_of_not_atEnds he hne hn',
      revWalk_nil, List.nil_append, List.append_nil]
    have h := g.wordImage_junction_of_not_atEnds he hne hqw hxy hxu hn
    rwa [show g.keepStrand he (g.firstKept he hne r) = g.first r from k₂ hn,
      show g.keepStrand he (g.firstKept he hne d) = g.first d from l₂ hn'] at h
  obtain ⟨md, hmd⟩ := g.exists_cut he hne r
  obtain ⟨hb, k, hk, hp⟩ := g.exists_headLink_wordImage_junction he hne hqw
    (fun h => ⟨(hmd h).1, (hmd h).2.1⟩) hxy hxu hn
  have hm : G.τ e ∈ G.marked →
      (g.first md).IsMarked ∧ G.SameVertex (G.τ e) (g.first md).over :=
    fun h => ⟨g.isMarked_first (hmd h).1, (hmd h).2.2⟩
  obtain ⟨hrE, Ur, hUr, Vr, hVr, kr, hr₁, hr₂, hr₃⟩ :=
    g.isTurnLinked_leg he hm (g.firstKept he hne r) rfl hn
  obtain ⟨hdE, Ud, hUd, Vd, hVd, kd, hd₁, hd₂, hd₃⟩ :=
    g.isTurnLinked_leg he hm (g.firstKept he hne d) rfl hb
  obtain ⟨kj, hj₂, hj₃⟩ := g.exists_headLink_junction he hm hf hfu hrE
  have hk' : G.τ e ∈ G.marked → -kr + kj + kd = k := fun h => by
    have hsum : chord (g.first r) (g.first d) + (Ud - Ur) + (Vd - Vr) =
        chord (g.keepStrand he (g.firstKept he hne r))
          (g.keepStrand he (g.firstKept he hne d)) := by
      calc chord (g.first r) (g.first d) + (Ud - Ur) + (Vd - Vr)
          = chord (g.first r) (g.first d) + (Ud + Vd) - (Ur + Vr) := by abel
        _ = _ := by
          rw [hr₁, hd₁]
          simp only [firstKept, chord]
          abel
    have hw := g.orderPairing_point_eq he hf hrE hn (g.not_onEdge_keepStrand he _) hb
      (g.not_onEdge_keepStrand he _) (hmd h).2.1 (g.not_onEdge_keepStrand he _)
      (g.isJoined_leg he (g.firstKept he hne md) rfl).2.1 (sub_mem hUd hUr) (sub_mem hVd hVr) hsum
      (m := g.first md)
    rw [← hk h, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, ← hj₂ h, ← hd₂ h,
      ← hr₂ h] at hw
    omega
  refine hp.trans ?_
  rw [← headLink_congr hn hk']
  have h₁ := (pathEquiv_revWalk_headLink hrE hn kr)
  have h₂ := (((hr₃.revWalk.trans h₁).append hj₃).trans
    (pathEquiv_headLink_trans hn hrE _ _ _)).append hd₃
  have h₃ := h₂.trans (pathEquiv_headLink_trans hn hdE _ _ _)
  refine PathEquiv.trans
    (((PathEquiv.refl _).append h₃.symm).append (PathEquiv.refl _)) ?_
  simp only [collapseTrack, revWalk_append, List.append_assoc]
  exact PathEquiv.refl _

/-- The images of the circles. -/
theorem pathEquiv_wordImage_forwardArc_first (hqw : qb.word = (collapseInsert he).blowUpWord)
    {d : K.Dart} (hd : d ∈ K.marked) :
    G.blowUp.PathEquiv
      (qb.wordImage ((g.collapseEdge he hne).forwardArc (g.firstKept he hne d)
        (g.firstKept he hne (K.σ d))))
      (G.blowUp.revWalk (g.collapseTrack he hne d) ++
        g.forwardArc (g.first d) (g.first (K.σ d)) ++ g.collapseTrack he hne (K.σ d)) := by
  have hf : (g.first d).SameVertex (g.first (K.σ d)) := g.sameVertex_first (sameVertex_σ d)
  have hfm : (g.first d).over ∈ G.marked := g.over_mem_marked (g.isMarked_first hd)
  obtain ⟨ld, -, ld'⟩ := g.isJoined_leg he (g.firstKept he hne d) rfl
  obtain ⟨ln, -, ln'⟩ := g.isJoined_leg he (g.firstKept he hne (K.σ d)) rfl
  by_cases hn : G.AtEnds e (g.keepStrand he (g.firstKept he hne d)).over
  swap
  · have hn' : ¬ G.AtEnds e (g.keepStrand he (g.firstKept he hne (K.σ d))).over := fun h =>
      hn (ld.1 ((atEnds_congr (g.sameVertex_over hf)).2 (ln.2 h)))
    have e₁ : g.keepStrand he (g.firstKept he hne d) = g.first d := ld' hn
    have e₂ : g.keepStrand he (g.firstKept he hne (K.σ d)) = g.first (K.σ d) := ln' hn'
    rw [g.collapseTrack_of_not_atEnds he hne hn, g.collapseTrack_of_not_atEnds he hne hn',
      revWalk_nil, List.nil_append, List.append_nil,
      g.wordImage_forwardArc_of_not_atEnds he hne hqw hn (by rw [e₁]; exact hfm)
        (by rw [e₁, e₂]; exact g.sameVertex_over hf), e₁, e₂]
  have hdE : G.AtEnds e (g.first d).over := ld.2 hn
  have hdv : G.SameVertex (G.τ e) (g.first d).over :=
    hdE.resolve_left fun h => he.notMem (h.mem_marked.2 hfm)
  have hnv : G.SameVertex (G.τ e) (g.first (K.σ d)).over := hdv.trans (g.sameVertex_over hf)
  have hτ : G.τ e ∈ G.marked := hdv.mem_marked.2 hfm
  have hb := ln.1 (Or.inr hnv)
  have hm : G.τ e ∈ G.marked →
      (g.first d).IsMarked ∧ G.SameVertex (G.τ e) (g.first d).over :=
    fun _ => ⟨g.isMarked_first hd, hdv⟩
  obtain ⟨-, Ud, hUd, Vd, hVd, kd, hd₁, hd₂, hd₃⟩ :=
    g.isTurnLinked_leg he hm (g.firstKept he hne d) rfl hn
  obtain ⟨hnE, Un, hUn, Vn, hVn, kn, hn₁, hn₂, hn₃⟩ :=
    g.isTurnLinked_leg he hm (g.firstKept he hne (K.σ d)) rfl hb
  set a := g.keepStrand he (g.firstKept he hne d) with ha
  set b := g.keepStrand he (g.firstKept he hne (K.σ d)) with hb'
  have hk : (if g.endPos e a < g.endPos e b then 0 else 1 : ℤ) =
      -kd + (if g.endPos e (g.first d) < g.endPos e (g.first (K.σ d)) then 0 else 1) + kn := by
    have hsum : chord (g.first d) (g.first (K.σ d)) + (Un - Ud) + (Vn - Vd) = chord a b := by
      calc chord (g.first d) (g.first (K.σ d)) + (Un - Ud) + (Vn - Vd)
          = chord (g.first d) (g.first (K.σ d)) + (Un + Vn) - (Ud + Vd) := by abel
        _ = _ := by
          rw [hd₁, hn₁]
          simp only [firstKept, chord]
          abel
    have hw := g.orderPairing_point_eq he hf hdE hn (g.not_onEdge_keepStrand he _) hb
      (g.not_onEdge_keepStrand he _) hn (g.not_onEdge_keepStrand he _)
      (g.isJoined_leg he (g.firstKept he hne d) rfl).2.1 (sub_mem hUn hUd) (sub_mem hVn hVd) hsum
      (m := g.first d)
    rw [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, ← hn₂ hτ, ← hd₂ hτ] at hw
    simp only [chord, map_sub, LinearMap.sub_apply, orderPairing_single, orderSign_self] at hw
    by_cases hσ : K.σ d = d
    · have e₁ : b = a := congrArg (fun z => g.keepStrand he (g.firstKept he hne z)) hσ
      rw [e₁, hσ, orderSign_self, orderSign_self] at hw
      rw [e₁, hσ, if_neg (_root_.lt_irrefl _), if_neg (_root_.lt_irrefl _)]
      omega
    · have h₀ : g.first (K.σ d) ≠ g.first d := fun h => hσ (g.first_injective h)
      have hba : b ≠ a := fun h => hσ (congrArg (fun z : Strand (g.deleteWord he) => z.1)
        (g.keepStrand_injective he h))
      rw [g.orderSign_eq_indicator he hb hn hba,
        g.orderSign_eq_indicator he (show G.AtEnds e (g.first (K.σ d)).over from hnE) hdE h₀]
        at hw
      omega
  rw [g.wordImage_forwardArc_atEnds he hne hqw hτ hn hb, g.forwardArc_eq_headLink he hdv hnv]
  have h₂ := (((hd₃.revWalk.trans (pathEquiv_revWalk_headLink hdE hn kd)).append
    (PathEquiv.refl (G.headLink e (g.first d).over (g.first (K.σ d)).over
      (if g.endPos e (g.first d) < g.endPos e (g.first (K.σ d)) then 0 else 1)))).trans
    (pathEquiv_headLink_trans hn hdE _ _ _)).append hn₃
  have h₃ := h₂.trans (pathEquiv_headLink_trans hn hnE _ _ _)
  rw [← hk] at h₃
  refine PathEquiv.trans ?_ ((((PathEquiv.refl (G.blowUp.revWalk (G.toHead e a.over))).append
    h₃.symm).append (PathEquiv.refl (G.toHead e b.over))).trans ?_)
  · have hh₁ := pathEquiv_revWalk_self (G := G.blowUp) (G.toHead e a.over)
    have hh₂ := pathEquiv_revWalk_self (G := G.blowUp) (G.toHead e b.over)
    refine PathEquiv.symm ?_
    simpa [headLink, List.append_assoc] using (hh₁.append (PathEquiv.refl (G.signedArc
      (G.insertBase e a.over) ((G.headPos e b.over : ℤ) - G.headPos e a.over +
        G.steps (G.τ e) (G.τ e) * (if g.endPos e a < g.endPos e b then 0 else 1))))).append hh₂
  · simp only [collapseTrack, revWalk_append, List.append_assoc, ← ha, ← hb']
    exact PathEquiv.refl _

/-- The image of a junction inside a word after the deletion. -/
theorem exists_wordImage_junctionAt (hqw : qb.word = (collapseInsert he).blowUpWord)
    {d : K.Dart} {n : ℕ} (hn : n + 1 < (g.deleteWord he d).length) :
    ∃ R, g.prefixWord d (g.keepStrand he ⟨d, ⟨n + 1, hn⟩⟩).2 =
      g.prefixWord d (g.keepStrand he ⟨d, ⟨n, by omega⟩⟩).2 ++
        ([Sum.inl (g.keepStrand he ⟨d, ⟨n, by omega⟩⟩).over] : List G.blowUp.Dart) ++ R ∧
      G.blowUp.PathEquiv (qb.wordImage ((g.collapseEdge he hne).junctionAt d (n + 1)))
        (G.blowUp.revWalk (G.toHead e (G.τ (g.keepStrand he ⟨d, ⟨n, by omega⟩⟩).over)) ++ R ++
          G.toHead e (g.keepStrand he ⟨d, ⟨n + 1, hn⟩⟩).over) := by
  set s : Strand (g.deleteWord he) := ⟨d, ⟨n, by omega⟩⟩ with hs
  set t : Strand (g.deleteWord he) := ⟨d, ⟨n + 1, hn⟩⟩ with ht
  have hlt := g.keepStrand_lt_of_lt he (s := s) (t := t) rfl (Nat.lt_succ_self n)
  have hi : ((g.keepStrand he s).2 : ℕ) + 1 < (g.word d).length :=
    lt_of_le_of_lt hlt (g.keepStrand he t).2.2
  set f := g.strandAt d (((g.keepStrand he s).2 : ℕ) + 1) hi with hfdef
  let x : Strand (g.deleteWord he) := (g.collapseEdge he hne).strandCross t (Nat.succ_ne_zero _)
  have hxy : x.SameVertex t := (g.collapseEdge he hne).sameVertex_strandCross _
  have hlen := (g.collapseEdge he hne).length_word_reverse d
  have hrev : s.IsRev x := by
    refine ⟨rfl, ?_⟩
    show n + ((g.deleteWord he d).length - (n + 1)) + 1 = (g.deleteWord he d).length
    omega
  obtain ⟨hx₁, hx₂⟩ := g.keepStrand_isRev he hrev
  have hxo : (g.keepStrand he x).over = G.τ (g.keepStrand he s).over :=
    g.toWalkMap.over_of_isRev (g.keepStrand_isRev he hrev)
  have hkx : g.keepStrand he x = g.strandCross f (Nat.succ_ne_zero _) := by
    refine strand_ext hx₁ ?_
    have hx₂' : ((g.keepStrand he s).2 : ℕ) + (g.keepStrand he x).2 + 1 = (g.word d).length := hx₂
    show ((g.keepStrand he x).2 : ℕ) = (g.word d).length - (((g.keepStrand he s).2 : ℕ) + 1)
    omega
  have hx0 : (x.2 : ℕ) ≠ 0 := by
    show (g.deleteWord he d).length - (n + 1) ≠ 0
    omega
  have hkx0 : ((g.keepStrand he x).2 : ℕ) ≠ 0 := by
    rw [hkx]
    show (g.word d).length - (((g.keepStrand he s).2 : ℕ) + 1) ≠ 0
    omega
  have hsv : (g.keepStrand he x).SameVertex f := hkx ▸ g.sameVertex_strandCross _
  have hjat : g.junctionAt d (((g.keepStrand he s).2 : ℕ) + 1) =
      g.junction (g.keepStrand he x) f := by
    rw [g.junctionAt_of_pos (Nat.succ_pos _) hi, hkx]
    rfl
  have hrun : ∀ (k : ℕ) (hk : k < (g.keepStrand he t).2), ((g.keepStrand he s).2 : ℕ) + 1 ≤ k →
      G.OnEdge e ((g.word d)[k]'(hk.trans (g.keepStrand he t).2.2)) := fun k hk hlow =>
    g.onEdge_of_lt_keepStrand he (t := t) (s := g.strandAt d k (hk.trans (g.keepStrand he t).2.2))
      rfl hk fun v hv hv' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | hv'
        · exact (g.keepStrand_lt_of_lt he (s := v) (t := s) hv hv').trans hlow
        · rw [strand_ext (t := s) hv hv']
          exact hlow
  rw [← hxo]
  have hpre := g.prefixWord_succ (d := d) (i := (g.keepStrand he s).2) (by omega)
  rw [hjat] at hpre
  show ∃ R, _ ∧ G.blowUp.PathEquiv (qb.wordImage ((g.collapseEdge he hne).junctionAt d (n + 1))) _
  rw [(g.collapseEdge he hne).junctionAt_of_pos (d := d) n.succ_pos hn]
  by_cases hE : G.AtEnds e (g.keepStrand he x).over
  · obtain ⟨md, hmd⟩ := g.exists_cut he hne d
    have hm : G.τ e ∈ G.marked →
        (g.first md).IsMarked ∧ G.SameVertex (G.τ e) (g.first md).over :=
      fun h => ⟨g.isMarked_first (hmd h).1, (hmd h).2.2⟩
    have hfE : G.AtEnds e f.over := (atEnds_congr (g.sameVertex_over hsv)).1 hE
    obtain ⟨htE, l, hl, hlk⟩ :=
      g.exists_isTurnLinked_run he hm (d := d) hlt (g.keepStrand he t).2.2 hfE hrun
    change G.AtEnds e (g.keepStrand he t).over at htE
    change g.IsTurnLinked e _ _ (g.keepStrand he t) l at hlk
    obtain ⟨U, hU, V, hV, kR, hUV, hkR, hR⟩ :=
      (IsTurnLinked.of_piece g he hm hsv hkx0 hE).trans hE hfE hlk
    refine ⟨g.junction (g.keepStrand he x) f ++ l, ?_, ?_⟩
    · rw [hl, hpre]
      simp only [List.append_assoc]
      rfl
    obtain ⟨-, k, hk, hp⟩ := g.exists_headLink_wordImage_junction he hne hqw
      (fun h => ⟨(hmd h).1, (hmd h).2.1⟩) hxy (fun h => hx0 h.1) hE
    have hk' : G.τ e ∈ G.marked → k = kR := fun h => by
      have hw := g.orderPairing_point_eq he (g.strandSameVertex_refl (g.keepStrand he x)) hE hE
        (g.not_onEdge_keepStrand he _) htE (g.not_onEdge_keepStrand he t) (hmd h).2.1
        (g.not_onEdge_keepStrand he _) (g.isJoined_leg he (g.firstKept he hne md) rfl).2.1 hU hV
        (by rw [chord_self, zero_add, hUV]) (m := g.first md)
      rw [chord_self, zero_add, ← hkR h] at hw
      have := hk h
      omega
    refine hp.trans (((PathEquiv.refl _).append ?_).append (PathEquiv.refl _))
    rw [headLink_congr hE hk']
    exact hR.symm
  · -- nothing was deleted in between
    have heq : ((g.keepStrand he s).2 : ℕ) + 1 = (g.keepStrand he t).2 := by
      refine le_antisymm hlt (not_lt.1 fun hlt' => hE ?_)
      have hon : G.OnEdge e f.over := hrun _ hlt' le_rfl
      exact (atEnds_congr (g.sameVertex_over hsv)).2 (atEnds_of_onEdge hon)
    have hft : f = g.keepStrand he t := strand_ext rfl heq
    refine ⟨g.junction (g.keepStrand he x) f, ?_, ?_⟩
    · rw [← heq, hpre]
      rfl
    refine (g.wordImage_junction_of_not_atEnds he hne hqw hxy (fun h => hx0 h.1) hE).trans ?_
    have hfn : ¬ G.AtEnds e (g.keepStrand he t).over := fun h => hE
      ((atEnds_congr (g.sameVertex_over hsv)).2 (hft ▸ h))
    rw [toHead, toHead, if_neg fun k => hE (Or.inl k), if_neg fun k => hfn (Or.inl k), hft,
      revWalk_nil, List.nil_append, List.append_nil]

/-- The image of a letter. -/
theorem wordImage_letter (hqw : qb.word = (collapseInsert he).blowUpWord)
    (s : Strand (g.deleteWord he)) :
    qb.wordImage ([Sum.inl s.over] : List (G.collapseEdge he).blowUp.Dart) =
      G.blowUp.revWalk (G.toHead e (g.keepStrand he s).over) ++
        ([Sum.inl (g.keepStrand he s).over] : List G.blowUp.Dart) ++
        G.toHead e (G.τ (g.keepStrand he s).over) := by
  rw [over_keepStrand]
  show qb.word (Sum.inl s.over) ++ [] = _
  rw [List.append_nil, hqw]
  exact edgeWord_collapseInsert he s.over

/-- The inner part of an image. -/
theorem pathEquiv_wordImage_innerWord_collapse (hqw : qb.word = (collapseInsert he).blowUpWord)
    (d : K.Dart) : ∀ n (hn : n < (g.deleteWord he d).length),
    G.blowUp.PathEquiv (qb.wordImage ((g.collapseEdge he hne).innerWord d (n + 1)))
      (G.blowUp.revWalk (g.collapseTrack he hne d) ++
        g.prefixWord d (g.keepStrand he ⟨d, ⟨n, hn⟩⟩).2 ++
        ([Sum.inl (g.keepStrand he ⟨d, ⟨n, hn⟩⟩).over] : List G.blowUp.Dart) ++
        G.toHead e (G.τ (g.keepStrand he ⟨d, ⟨n, hn⟩⟩).over)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    rw [(g.collapseEdge he hne).innerWord_succ (d := d) hn, junctionAt_zero, innerWord,
      List.nil_append, List.nil_append]
    refine PathEquiv.trans (PathEquiv.of_eq (g.wordImage_letter he hqw ⟨d, ⟨0, hn⟩⟩)) ?_
    refine PathEquiv.symm ?_
    rw [collapseTrack, revWalk_append]
    simp only [List.append_assoc]
    refine (PathEquiv.refl _).append ?_
    have h := (pathEquiv_revWalk_self (G := G.blowUp)
      (g.prefixWord d (g.keepStrand he (g.firstKept he hne d)).2)).append
        (PathEquiv.refl (([Sum.inl (g.keepStrand he ⟨d, ⟨0, hn⟩⟩).over] : List G.blowUp.Dart) ++
          G.toHead e (G.τ (g.keepStrand he ⟨d, ⟨0, hn⟩⟩).over)))
    simp only [List.append_assoc, List.nil_append] at h ⊢
    exact h
  | succ n ih =>
    intro hn
    obtain ⟨R, hR, hJ⟩ := g.exists_wordImage_junctionAt he hne hqw hn
    rw [(g.collapseEdge he hne).innerWord_succ (d := d) hn, WalkMap.wordImage_append,
      WalkMap.wordImage_append]
    refine ((ih (by omega)).append (hJ.append
      (PathEquiv.of_eq (g.wordImage_letter he hqw ⟨d, ⟨n + 1, hn⟩⟩)))).trans ?_
    rw [hR]
    set w := (g.keepStrand he ⟨d, ⟨n, by omega⟩⟩).over
    set w' := (g.keepStrand he ⟨d, ⟨n + 1, hn⟩⟩).over
    set P := g.prefixWord d (g.keepStrand he ⟨d, ⟨n, by omega⟩⟩).2
    set C := G.blowUp.revWalk (g.collapseTrack he hne d)
    have h₁ := pathEquiv_self_revWalk (G := G.blowUp) (G.toHead e (G.τ w))
    have h₂ := pathEquiv_self_revWalk (G := G.blowUp) (G.toHead e w')
    have h := ((((PathEquiv.refl (C ++ P ++ ([Sum.inl w] : List G.blowUp.Dart))).append h₁).append
      (PathEquiv.refl R)).append h₂).append
        (PathEquiv.refl (([Sum.inl w'] : List G.blowUp.Dart) ++ G.toHead e (G.τ w')))
    simp only [List.append_assoc, List.nil_append] at h ⊢
    exact h

/-- The image of a dart. -/
theorem pathEquiv_wordImage_edgeWord_collapse (hqw : qb.word = (collapseInsert he).blowUpWord)
    (d : K.Dart) :
    G.blowUp.PathEquiv (qb.wordImage ((g.collapseEdge he hne).edgeWord d))
      (G.blowUp.revWalk (g.collapseTrack he hne (rep K d)) ++ g.edgeWord d ++
        g.collapseTrack he hne (rep K (K.τ d))) := by
  have hends : ∀ r c : K.Dart, K.SameVertex r c → (r ∈ K.marked → r = c) →
      G.blowUp.PathEquiv
        (qb.wordImage ((g.collapseEdge he hne).junction ((g.collapseEdge he hne).first r)
          ((g.collapseEdge he hne).first c)))
        (G.blowUp.revWalk (g.collapseTrack he hne r) ++ g.junction (g.first r) (g.first c) ++
          g.collapseTrack he hne c) := by
    intro r c hrc hm
    by_cases hr : r ∈ K.marked
    · rw [hm hr, junction_self, junction_self, WalkMap.wordImage_nil, List.append_nil]
      exact (pathEquiv_revWalk_self _).symm
    · exact g.pathEquiv_wordImage_junction_first he hne hqw hrc hr
  have hL := hends _ _ (sameVertex_rep d) fun h => rep_of_mem (rep_mem_marked.1 h)
  have hR := hends _ _ (sameVertex_rep (K.τ d)).symm fun h => (rep_of_mem h).symm
  have hlen : 0 < (g.deleteWord he d).length :=
    List.length_pos_of_ne_nil (keptWord_ne_nil he (hne d))
  have hI := g.pathEquiv_wordImage_innerWord_collapse he hne hqw d
    ((g.deleteWord he d).length - 1) (by omega)
  rw [Nat.sub_add_cancel hlen] at hI
  set s : Strand (g.deleteWord he) := ⟨d, ⟨(g.deleteWord he d).length - 1, by omega⟩⟩
  have hrev : s.IsRev (g.firstKept he hne (K.τ d)) := by
    refine ⟨rfl, ?_⟩
    show (g.deleteWord he d).length - 1 + 0 + 1 = (g.deleteWord he d).length
    omega
  obtain ⟨-, hr₂⟩ := g.keepStrand_isRev he hrev
  have hro := g.toWalkMap.over_of_isRev (g.keepStrand_isRev he hrev)
  have hinner : g.innerWord d (g.word d).length = g.prefixWord d (g.keepStrand he s).2 ++
      ([Sum.inl (g.keepStrand he s).over] : List G.blowUp.Dart) ++
      G.blowUp.revWalk (g.prefixWord (K.τ d)
        (g.keepStrand he (g.firstKept he hne (K.τ d))).2) := by
    have hr₂' : ((g.keepStrand he s).2 : ℕ) +
        (g.keepStrand he (g.firstKept he hne (K.τ d))).2 + 1 = (g.word d).length := hr₂
    rw [show ((g.keepStrand he (g.firstKept he hne (K.τ d))).2 : ℕ) =
        (g.word d).length - (((g.keepStrand he s).2 : ℕ) + 1) by omega,
      g.innerWord_length_eq (d := d) (i := (g.keepStrand he s).2) (g.keepStrand he s).2.2,
      g.innerWord_succ (d := d) (g.keepStrand he s).2.2]
    simp only [prefixWord, List.append_assoc]
    rfl
  rw [(g.collapseEdge he hne).edgeWord_eq, g.edgeWord_eq, WalkMap.wordImage_append,
    WalkMap.wordImage_append, hinner]
  refine ((hL.append hI).append hR).trans ?_
  simp only [← hro]
  have h₁ := pathEquiv_self_revWalk (G := G.blowUp) (g.collapseTrack he hne d)
  have h₂ : G.blowUp.PathEquiv
      (G.toHead e (g.keepStrand he (g.firstKept he hne (K.τ d))).over ++
        G.blowUp.revWalk (g.collapseTrack he hne (K.τ d)))
      (G.blowUp.revWalk (g.prefixWord (K.τ d)
        (g.keepStrand he (g.firstKept he hne (K.τ d))).2)) := by
    rw [collapseTrack, revWalk_append, ← List.append_assoc]
    simpa using (pathEquiv_self_revWalk (G := G.blowUp)
      (G.toHead e (g.keepStrand he (g.firstKept he hne (K.τ d))).over)).append
        (PathEquiv.refl (G.blowUp.revWalk (g.prefixWord (K.τ d)
          (g.keepStrand he (g.firstKept he hne (K.τ d))).2)))
  have h := (((((PathEquiv.refl (G.blowUp.revWalk (g.collapseTrack he hne (rep K d)) ++
      g.junction (g.first (rep K d)) (g.first d))).append h₁).append
    (PathEquiv.refl (g.prefixWord d (g.keepStrand he s).2 ++
      ([Sum.inl (g.keepStrand he s).over] : List G.blowUp.Dart)))).append h₂).append
    (PathEquiv.refl (g.junction (g.first (K.τ d)) (g.first (rep K (K.τ d))) ++
      g.collapseTrack he hne (rep K (K.τ d)))))
  simp only [List.append_assoc, List.nil_append] at h ⊢
  exact h

/-- **Deleting the letters of a collapsed edge and inserting the edge again is homotopic to the
given map.** -/
theorem homotopic_collapseEdge {gb : WalkMap K.blowUp G.blowUp}
    {hb : WalkMap K.blowUp (G.collapseEdge he).blowUp}
    (hgw : gb.word = g.blowUpWord) (hgb : gb.base = g.blowUpBase)
    (hqw : qb.word = (collapseInsert he).blowUpWord)
    (hqb : qb.base = (collapseInsert he).blowUpBase)
    (hhw : hb.word = (g.collapseEdge he hne).blowUpWord)
    (hhb : hb.base = (g.collapseEdge he hne).blowUpBase) : gb.Homotopic (qb.comp hb) := by
  let c₀ : K.blowUp.Dart → K.Dart := fun x => match x with
    | .inl d => rep K d
    | .inr (d, true) => d.1
    | .inr (d, false) => K.σ d.1
  refine ⟨fun x => g.collapseTrack he hne (c₀ x), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hgx : gb.base x = Sum.inl (g.base (c₀ x)) := by
      rw [hgb]
      rcases x with d | ⟨d, _ | _⟩ <;> rfl
    have hhx : hb.base x = Sum.inl ((g.collapseEdge he hne).base (c₀ x)) := by
      rw [hhb]
      rcases x with d | ⟨d, _ | _⟩ <;> rfl
    rw [hgx, WalkMap.comp_base, hhx, hqb]
    refine (g.isWalk_collapseTrack he hne (c₀ x)).congr_end ?_
    set z := (g.collapseEdge he hne).base (c₀ x)
    show G.blowUp.SameVertex (Sum.inl (G.insertBase e z.1))
      (Sum.inl ((collapseInsert he).base (rep _ z)))
    by_cases hz : z ∈ (G.collapseEdge he).marked
    · rw [rep_of_mem hz]
      exact SameVertex.refl _ _
    · have hv : G.SameVertex (G.insertBase e z.1) ((collapseInsert he).base (rep _ z)) :=
        ((collapseInsert he).toWalkMap.sameVertex_base (sameVertex_rep z)).symm
      obtain ⟨n, hn⟩ := hv.exists_nat_pow_eq
      rw [← hn]
      exact blowUp_sameVertex_inl_pow (insertBase_notMem he hz) n
  · rcases x with d | ⟨d, _ | _⟩
    · by_cases hd : d ∈ K.marked
      · simp only [K.blowUp_σ_inl hd, c₀, rep_of_mem hd]
      · simp only [show K.blowUp.σ (.inl d) = .inl (K.σ d) from dif_neg hd, c₀,
          rep_eq_rep (sameVertex_σ d) hd]
    · show g.collapseTrack he hne (rep K (K.σ d.1)) = _
      rw [rep_of_mem ((K.σ_mem_marked _).2 d.2)]
    · show g.collapseTrack he hne (K.σ (K.σ⁻¹ d.1)) = _
      rw [show K.σ (K.σ⁻¹ d.1) = d.1 from K.σ.apply_symm_apply d.1]
  · rw [WalkMap.comp_word, hhw, hgw]
    rcases x with d | ⟨d, _ | _⟩
    · exact g.pathEquiv_wordImage_edgeWord_collapse he hne hqw d
    · show G.blowUp.PathEquiv (qb.wordImage ((G.collapseEdge he).blowUp.revWalk
          ((g.collapseEdge he hne).forwardArc ((g.collapseEdge he hne).first d.1)
            ((g.collapseEdge he hne).first (K.σ d.1)))))
        (G.blowUp.revWalk (g.collapseTrack he hne (K.σ d.1)) ++
          G.blowUp.revWalk (g.forwardArc (g.first d.1) (g.first (K.σ d.1))) ++
          g.collapseTrack he hne d.1)
      rw [WalkMap.wordImage_revWalk]
      refine (g.pathEquiv_wordImage_forwardArc_first he hne hqw d.2).revWalk.trans ?_
      simp only [revWalk_append, revWalk_revWalk, List.append_assoc]
      exact PathEquiv.refl _
    · exact g.pathEquiv_wordImage_forwardArc_first he hne hqw d.2

end FatMap

end FatGraph

end Surface

end
