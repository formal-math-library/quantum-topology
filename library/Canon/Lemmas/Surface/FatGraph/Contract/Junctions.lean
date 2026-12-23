/-
The junctions of a fat map after a collapsed edge is inserted again.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.InsertWord
import Canon.Lemmas.Surface.FatGraph.Contract.Winding

/-!
# Junctions after deletion and insertion

The insertion of the collapsed edge carries the arcs and junctions of the map with deleted
letters to arcs and linking paths of the given map.

## Main results

* `Surface.FatGraph.FatMap.wordImage_forwardArc_atEnds`: arcs over the new vertex.
* `Surface.FatGraph.FatMap.wordImage_forwardArc_of_not_atEnds`: arcs elsewhere.
* `Surface.FatGraph.FatMap.exists_headLink_wordImage_junction`: junctions over the new vertex.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

namespace FatMap

variable (g : FatMap K G) (he : G.IsCollapsibleEdge e) (hne : ∀ d, ∃ x ∈ g.word d, ¬ G.OnEdge e x)
  {qb : WalkMap (G.collapseEdge he).blowUp G.blowUp}

/-- The arcs over the new vertex. -/
theorem wordImage_forwardArc_atEnds (hqw : qb.word = (collapseInsert he).blowUpWord)
    {x y : Strand (g.deleteWord he)} (hm : G.τ e ∈ G.marked)
    (hx : G.AtEnds e (g.keepStrand he x).over) (hy : G.AtEnds e (g.keepStrand he y).over) :
    qb.wordImage ((g.collapseEdge he hne).forwardArc x y) =
      G.signedArc (G.insertBase e (g.keepStrand he x).over)
        ((G.headPos e (g.keepStrand he y).over : ℤ) - G.headPos e (g.keepStrand he x).over +
          G.steps (G.τ e) (G.τ e) *
            (if g.endPos e (g.keepStrand he x) < g.endPos e (g.keepStrand he y) then 0
                else 1)) := by
  have hx' : G.AtEnds e x.over.1 := by rw [← g.over_keepStrand he]; exact hx
  have hy' : G.AtEnds e y.over.1 := by rw [← g.over_keepStrand he]; exact hy
  have hxm : x.over ∈ (G.collapseEdge he).marked := (he.mem_marked_iff hx').2 hm
  have hv : (G.collapseEdge he).SameVertex x.over y.over :=
    he.sameVertex_iff.2 (Or.inr ⟨hx', hy'⟩)
  rw [forwardArc_eq]
  by_cases hl : (g.collapseEdge he hne).lt x y
  · have ho : (g.keepStrand he x).over = (g.keepStrand he y).over := g.lt_over _ _ hl
    rw [(g.collapseEdge he hne).arcLen_of_lt hl, if_pos ((g.lt_iff_endPos _ _ ho).1 hl), ho]
    simp [circleArc]
  · rw [(g.collapseEdge he hne).arcLen_of_not_lt hl,
      IsLexComp.wordImage_circleArc (g := collapseInsert he) hqw hxm _ (steps_pos hv)
        (steps_le_self hv), pow_steps hv, forwardArc_collapseInsert he hx' hy',
      g.over_keepStrand he x, g.over_keepStrand he y]
    refine congrArg (fun c : ℤ => G.signedArc _ (_ + _ * c)) (if_congr ?_ rfl rfl)
    rw [← g.over_keepStrand he x, ← g.over_keepStrand he y]
    by_cases ho : (g.keepStrand he x).over = (g.keepStrand he y).over
    · rw [ho]
      exact iff_of_false (_root_.lt_irrefl _) fun h => hl ((g.lt_iff_endPos _ _ ho).2 h)
    · refine ⟨fun h => g.endPos_lt_of_endKey_lt _ _ h, fun h => lt_of_not_ge fun hle => ?_⟩
      rcases hle.lt_or_eq with k | k
      · exact (g.endPos_lt_of_endKey_lt (e := e) _ _ k).not_gt h
      · exact ho (he.endKey_injOn hx hy k.symm)

/-- The arcs over the other vertices. -/
theorem wordImage_forwardArc_of_not_atEnds (hqw : qb.word = (collapseInsert he).blowUpWord)
    {x y : Strand (g.deleteWord he)} (hx : ¬ G.AtEnds e (g.keepStrand he x).over)
    (hm : (g.keepStrand he x).over ∈ G.marked)
    (hv : G.SameVertex (g.keepStrand he x).over (g.keepStrand he y).over) :
    qb.wordImage ((g.collapseEdge he hne).forwardArc x y) =
      g.forwardArc (g.keepStrand he x) (g.keepStrand he y) := by
  have hy : ¬ G.AtEnds e (g.keepStrand he y).over := fun h => hx ((atEnds_congr hv).2 h)
  rw [g.over_keepStrand he] at hx hy hm
  rw [g.over_keepStrand he, g.over_keepStrand he] at hv
  have hxm : x.over ∈ (G.collapseEdge he).marked := Or.inl hm
  have hv' : (G.collapseEdge he).SameVertex x.over y.over := he.sameVertex_iff.2 (Or.inl hv)
  rw [forwardArc_eq, forwardArc_eq]
  by_cases hl : (g.collapseEdge he hne).lt x y
  · rw [(g.collapseEdge he hne).arcLen_of_lt hl, g.arcLen_of_lt hl]
    rfl
  · rw [(g.collapseEdge he hne).arcLen_of_not_lt hl,
      IsLexComp.wordImage_circleArc (g := collapseInsert he) hqw hxm _ (steps_pos hv')
        (steps_le_self hv'), pow_steps hv', g.arcLen_of_not_lt hl, forwardArc_eq]
    have hb : ∀ {z : (G.collapseEdge he).Dart}, ¬ G.AtEnds e z.1 →
        ((collapseInsert he).first z).over = z.1 := fun {z} hz => by
      rw [over_first_collapseInsert]
      exact if_neg fun k => hz (Or.inl k)
    rw [arcLen_of_not_lt _ fun k => ?_, hb hx, hb hy, g.over_keepStrand he, g.over_keepStrand he]
    have ho := (collapseInsert he).lt_over _ _ k
    rw [hb hx, hb hy] at ho
    have hxy : x.over = y.over := Subtype.ext ho
    rw [hxy] at k
    exact (collapseInsert he).lt_irrefl _ k

/-- The first kept strand of a dart is linked to the first strand by the image up to it. -/
theorem isTurnLinked_leg {m : g.Strands}
    (hm : G.τ e ∈ G.marked → m.IsMarked ∧ G.SameVertex (G.τ e) m.over)
    (s : Strand (g.deleteWord he)) (h : (s.2 : ℕ) = 0)
    (hs : G.AtEnds e (g.keepStrand he s).over) :
    G.AtEnds e (g.first s.1).over ∧ g.IsTurnLinked e m (g.first s.1) (g.keepStrand he s)
      (g.prefixWord s.1 (g.keepStrand he s).2) := by
  have hf := (g.isJoined_leg he s h).1.2 hs
  obtain ⟨-, l, hl, hlk⟩ := g.exists_isTurnLinked_run he hm (d := s.1) (Nat.zero_le _)
    (g.keepStrand he s).2.2 hf fun k hk _ => g.onEdge_of_lt_keepStrand he (t := s)
      (s := g.strandAt s.1 k (hk.trans (g.keepStrand he s).2.2)) rfl hk fun u _ hu => by omega
  rw [prefixWord_zero, List.nil_append] at hl
  rw [← hl] at hlk
  exact ⟨hf, hlk⟩

/-- The marked strand over the head is kept marked. -/
theorem isMarked_firstKept {d : K.Dart} (hd : d ∈ K.marked) :
    ((g.collapseEdge he hne).first d).IsMarked :=
  (g.collapseEdge he hne).isMarked_first hd

/-- A junction over the new vertex makes the turns which the kept strands make. -/
theorem exists_headLink_wordImage_junction (hqw : qb.word = (collapseInsert he).blowUpWord)
    {md : K.Dart} (hcut : G.τ e ∈ G.marked → md ∈ K.marked ∧
      G.AtEnds e (g.keepStrand he (g.firstKept he hne md)).over)
    {x y : Strand (g.deleteWord he)} (hxy : x.SameVertex y) (hxu : ¬ x.IsMarked)
    (hx : G.AtEnds e (g.keepStrand he x).over) :
    G.AtEnds e (g.keepStrand he y).over ∧ ∃ k : ℤ,
      (G.τ e ∈ G.marked → 2 * k = orderPairing (g.endPos e)
        (chord (g.keepStrand he x) (g.keepStrand he y))
        (point (g.keepStrand he (g.firstKept he hne md)))) ∧
      G.blowUp.PathEquiv (qb.wordImage ((g.collapseEdge he hne).junction x y))
        (G.blowUp.revWalk (G.toHead e (g.keepStrand he x).over) ++
          G.headLink e (g.keepStrand he x).over (g.keepStrand he y).over k ++
          G.toHead e (g.keepStrand he y).over) := by
  have hxo := g.over_keepStrand he x
  have hyo := g.over_keepStrand he y
  have hv := (g.collapseEdge he hne).sameVertex_over hxy
  have hy : G.AtEnds e (g.keepStrand he y).over := by
    rw [hxo] at hx
    rw [hyo]
    exact (he.sameVertex_iff.1 hv).elim (fun k => (atEnds_congr k).1 hx) And.right
  refine ⟨hy, ?_⟩
  by_cases hm : G.τ e ∈ G.marked
  swap
  · refine ⟨0, fun h => absurd h hm, ?_⟩
    have hxm : x.over ∉ (G.collapseEdge he).marked := fun h =>
      hm ((he.mem_marked_iff (by rw [← hxo]; exact hx)).1 h)
    rw [junction_of_notMem _ hxy hxm, WalkMap.wordImage_nil, headLink_of_notMem hm hx]
    have h₁ := pathEquiv_revWalk_self (G := G.blowUp) (G.toHead e (g.keepStrand he x).over)
    have h₂ := pathEquiv_revWalk_self (G := G.blowUp) (G.toHead e (g.keepStrand he y).over)
    simpa only [List.append_assoc, List.nil_append, List.append_nil] using (h₁.append h₂).symm
  obtain ⟨hmd, hmE⟩ := hcut hm
  set M' : Strand (g.deleteWord he) := g.firstKept he hne md with hM'
  have hMk : g.keepStrand he M' = g.keepStrand he (g.firstKept he hne md) := rfl
  have hMm : M'.IsMarked := g.isMarked_firstKept he hne hmd
  have hmv : (G.collapseEdge he).SameVertex M'.over x.over :=
    he.sameVertex_iff.2 (Or.inr ⟨by rw [← g.over_keepStrand he M', hMk]; exact hmE,
      by rw [← hxo]; exact hx⟩)
  have hxM : g.keepStrand he x ≠ g.keepStrand he M' := fun h =>
    hxu (g.keepStrand_injective he h ▸ hMm)
  have hyM : g.keepStrand he y ≠ g.keepStrand he M' := fun h =>
    hxu (((g.collapseEdge he hne).isMarked_iff_of_sameVertex hxy).2
      (g.keepStrand_injective he h ▸ hMm))
  have hME : G.AtEnds e (g.keepStrand he M').over := by rw [hMk]; exact hmE
  refine ⟨(if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he y) then 0 else 1) -
    (if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he x) then 0 else 1),
    fun _ => ?_, ?_⟩
  · rw [← hMk, chord, map_sub, LinearMap.sub_apply, orderPairing_single, orderPairing_single,
      g.orderSign_eq_indicator he hy hME hyM, g.orderSign_eq_indicator he hx hME hxM]
    omega
  · refine (qb.pathEquiv_wordImage
      ((g.collapseEdge he hne).pathEquiv_junction hxy hxu hMm hmv)).trans ?_
    rw [WalkMap.wordImage_append, WalkMap.wordImage_revWalk,
      g.wordImage_forwardArc_atEnds he hne hqw hm hME hx,
      g.wordImage_forwardArc_atEnds he hne hqw hm hME hy]
    have hZ : ∀ {b : G.Dart} (c : ℤ), G.blowUp.PathEquiv
        (G.signedArc (G.insertBase e (g.keepStrand he M').over)
          ((G.headPos e b : ℤ) - G.headPos e (g.keepStrand he M').over +
            G.steps (G.τ e) (G.τ e) * c))
        (G.blowUp.revWalk (G.toHead e (g.keepStrand he M').over) ++
          G.headLink e (g.keepStrand he M').over b c ++ G.toHead e b) := fun {b} c => by
      have h₁ := pathEquiv_revWalk_self (G := G.blowUp) (G.toHead e (g.keepStrand he M').over)
      have h₂ := pathEquiv_revWalk_self (G := G.blowUp) (G.toHead e b)
      rw [headLink]
      refine PathEquiv.symm ?_
      simpa [List.append_assoc] using (h₁.append (PathEquiv.refl (G.signedArc
        (G.insertBase e (g.keepStrand he M').over)
          ((G.headPos e b : ℤ) - G.headPos e (g.keepStrand he M').over +
            G.steps (G.τ e) (G.τ e) * c)))).append h₂
    refine ((hZ _).revWalk.append (hZ _)).trans ?_
    rw [revWalk_append, revWalk_append, revWalk_revWalk]
    have h₁ := (pathEquiv_revWalk_headLink hME hx
      (if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he x) then 0 else 1))
    have h₂ := pathEquiv_headLink_trans hx hME (g.keepStrand he y).over
      (-(if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he x) then 0 else 1))
      (if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he y) then 0 else 1)
    rw [neg_add_eq_sub] at h₂
    refine PathEquiv.trans ?_ (((PathEquiv.refl _).append ((h₁.append (PathEquiv.refl _)).trans
      h₂)).append (PathEquiv.refl _))
    simpa [List.append_assoc] using pathEquiv_append_revWalk_append
      (G.blowUp.revWalk (G.toHead e (g.keepStrand he x).over) ++
        G.blowUp.revWalk (G.headLink e (g.keepStrand he M').over (g.keepStrand he x).over
          (if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he x) then 0 else 1)))
      (G.toHead e (g.keepStrand he M').over)
      (G.headLink e (g.keepStrand he M').over (g.keepStrand he y).over
          (if g.endPos e (g.keepStrand he M') < g.endPos e (g.keepStrand he y) then 0 else 1) ++
        G.toHead e (g.keepStrand he y).over)

/-- Junctions away from the ends of the edge are kept. -/
theorem wordImage_junction_of_not_atEnds (hqw : qb.word = (collapseInsert he).blowUpWord)
    {x y : Strand (g.deleteWord he)} (hxy : x.SameVertex y) (hxu : ¬ x.IsMarked)
    (hx : ¬ G.AtEnds e (g.keepStrand he x).over) :
    G.blowUp.PathEquiv (qb.wordImage ((g.collapseEdge he hne).junction x y))
      (g.junction (g.keepStrand he x) (g.keepStrand he y)) := by
  obtain ⟨hab, h0⟩ := g.sameVertex_keepStrand_of_not_atEnds he hxy hx
  have hxo := g.over_keepStrand he x
  have hau : ¬ (g.keepStrand he x).IsMarked := fun h => hxu ⟨h0.1 h.1, h.2⟩
  by_cases hm : (g.keepStrand he x).over ∈ G.marked
  swap
  · have hxm : x.over ∉ (G.collapseEdge he).marked := fun h =>
      h.elim (fun h => hm (hxo ▸ h)) fun h => hx (Or.inl (hxo ▸ h.1))
    rw [junction_of_notMem _ hxy hxm, g.junction_of_notMem hab hm]
    exact PathEquiv.refl _
  obtain ⟨md, hmd, hmv⟩ := g.exists_marked_over _ hm
  set M' : Strand (g.deleteWord he) := g.firstKept he hne md
  have hMm : M'.IsMarked := g.isMarked_firstKept he hne hmd
  obtain ⟨hleg, -, hlast⟩ := g.isJoined_leg he M' rfl
  rw [← g.over_first] at hmv
  have hMn : ¬ G.AtEnds e (g.keepStrand he M').over := fun h =>
    hx ((atEnds_congr hmv).1 (hleg.2 h))
  have hMk : g.keepStrand he M' = g.first md := hlast hMn
  have hmx : (G.collapseEdge he).SameVertex M'.over x.over := by
    refine he.sameVertex_iff.2 (Or.inl ?_)
    rw [← g.over_keepStrand he M', ← hxo, hMk]
    exact hmv
  refine (qb.pathEquiv_wordImage
    ((g.collapseEdge he hne).pathEquiv_junction hxy hxu hMm hmx)).trans ?_
  have hv := g.sameVertex_over hab
  rw [WalkMap.wordImage_append, WalkMap.wordImage_revWalk,
    g.wordImage_forwardArc_of_not_atEnds he hne hqw hMn
      (by rw [hMk]; exact g.over_mem_marked (g.isMarked_first hmd)) (by rw [hMk]; exact hmv),
    g.wordImage_forwardArc_of_not_atEnds he hne hqw hMn
      (by rw [hMk]; exact g.over_mem_marked (g.isMarked_first hmd))
      (by rw [hMk]; exact hmv.trans hv), hMk]
  exact (g.pathEquiv_junction hab hau (g.isMarked_first hmd) hmv).symm

end FatMap

end FatGraph

end Surface

end
