/-
Shrinking invariant monogons does not change the blown up map up to homotopy.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.CapJunctions

/-!
# The homotopy for shrunk monogons

The map of blown up graphs from the graph without monogons intertwines the blow-up of the map
without the letters of the monogons with that of the given map, up to homotopy.  The tracks are
the images of the darts up to their first strands which stay.

## Main definitions

* `Surface.FatGraph.FatMap.capTrack`: the track at the image of a vertex.

## Main results

* `Surface.FatGraph.FatMap.homotopic_capMap`: the homotopy.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {L : Set G.Dart} {c : G.Dart}

namespace FatMap

variable {g : FatMap G G} (hL : G.IsMonogonSet L) (hg : g.IsLoopInvariant L)

/-- The track of the homotopy at the tail of a dart. -/
def capTrack (d : (G.capLoops hL).Dart) : List G.blowUp.Dart :=
  g.junction (g.first (rep G d.1)) (g.first d.1) ++
    g.prefixWord d.1 (g.capKeep hL ((g.capMap hL hg).first d)).2

include hL

/-- The image of a dart up to a first strand off the loop. -/
theorem pathEquiv_prefixWord_leg (hc : c ∈ L) {s : g.Strands} (h : g.IsLeg c s) :
    G.blowUp.PathEquiv (g.prefixWord s.1 s.2) (G.loopWord c (g.runLevel c s.1 s.2)) := by
  have h' := g.pathEquiv_prefixWord_run (c := c) (hL.notMem_marked c hc) (Nat.zero_le (s.2 : ℕ))
    s.2.2 (fun k hk _ => h.2 k hk) fun k hk hk0 => by
      rcases hk.lt_or_eq with hk | rfl
      · rcases h.2 k hk with e | e <;> rw [e]
        exact hL.sameVertex_τ hc
      · exact h.1.1
  rwa [prefixWord_zero, runLevel_zero, sub_zero, List.nil_append] at h'

/-- The image of a reversed monogon goes round its target once against its direction. -/
theorem pathEquiv_edgeWord_loop (hc : c ∈ L) {b : G.Dart} (hb : b ∈ L) (H : g.IsLoopOver c b)
    {m : g.Strands} (hm : m.1 = G.σ b) (hleg : g.IsLeg c m) :
    G.blowUp.PathEquiv (g.edgeWord (G.τ b)) (G.loopWord c 1) := by
  have hD := H.level_eq (N := 2 * Fintype.card g.Strands + 2 + 1) hm hleg (Nat.lt_succ_self _)
  have hnm : ∀ d, G.SameVertex b d →
      g.junction (g.first (rep G d)) (g.first d) = [] := fun d hd => by
    refine g.junction_of_notMem (g.sameVertex_first_rep d) ?_
    rw [g.over_first]
    exact fun h => hL.notMem_marked c hc
      ((H.sameVertex_base_of (hd.trans (sameVertex_rep d).symm)).mem_marked.2 h)
  have hnm' : ∀ d, G.SameVertex b d →
      g.junction (g.first d) (g.first (rep G d)) = [] := fun d hd => by
    rw [← g.revWalk_junction_rep, hnm d hd]
    rfl
  have hlen := List.length_pos_of_ne_nil (g.word_ne_nil b)
  obtain ⟨n, hn⟩ : ∃ n, (g.word b).length = n + 1 := ⟨(g.word b).length - 1, by omega⟩
  have hv : ∀ k (hk : k < (g.word b).length), G.SameVertex c ((g.word b)[k]) := fun k hk => by
    rcases H.mem_word _ (List.getElem_mem hk) with e | e <;> rw [e]
    exact hL.sameVertex_τ hc
  have h := g.pathEquiv_prefixWord_run (c := c) (hL.notMem_marked c hc) (Nat.zero_le n)
    (show n < (g.word b).length by omega) (fun k _ _ => H.mem_word _ (List.getElem_mem _))
    fun k hk _ => hv k (by omega)
  rw [prefixWord_zero, runLevel_zero, sub_zero, List.nil_append] at h
  have e : g.edgeWord b = g.prefixWord b n ++
      ([Sum.inl ((g.word b)[n]'(by omega))] : List G.blowUp.Dart) := by
    rw [g.edgeWord_eq, hnm b (SameVertex.refl G b), hnm' _ (hL.sameVertex_τ hb), List.nil_append,
      List.append_nil, show g.innerWord b (g.word b).length = g.innerWord b (n + 1) from
        congrArg _ hn, g.innerWord_succ (by omega), prefixWord, List.append_assoc]
  rw [show g.runLevel c b (g.word b).length = g.runLevel c b (n + 1) from congrArg _ hn,
    g.runLevel_succ (by omega)] at hD
  have hlast : ([Sum.inl ((g.word b)[n]'(by omega))] : List G.blowUp.Dart) =
      G.loopWord c (G.loopLevel c ((g.word b)[n]'(by omega))) := by
    rcases H.mem_word _ (List.getElem_mem (show n < (g.word b).length by omega)) with e | e <;>
      rw [e]
    · rw [show G.loopLevel c c = -1 from if_pos rfl, ← revWalk_loopWord, loopWord_one]
      exact (congrArg (fun d => ([Sum.inl d] : List G.blowUp.Dart)) (G.τ_τ c).symm)
    · rw [show G.loopLevel c (G.τ c) = 1 by rw [loopLevel, if_neg (G.τ_ne c), if_pos rfl],
        loopWord_one]
  have hb' : G.blowUp.PathEquiv (g.edgeWord b) (G.loopWord c (-1)) := by
    rw [e, hlast]
    exact ((h.append (PathEquiv.refl _)).trans (pathEquiv_loopWord_add _ _)).trans
      (PathEquiv.of_eq (by rw [hD]))
  have := hb'.revWalk
  rwa [g.revWalk_edgeWord, revWalk_loopWord, neg_neg] at this

include hg

/-- Junctions at the tails of darts. -/
theorem pathEquiv_wordImage_junction_tracks {r d : (G.capLoops hL).Dart}
    (hrd : (G.capLoops hL).SameVertex r d) (hm : r ∈ (G.capLoops hL).marked → r = d) :
    G.blowUp.PathEquiv
      (hL.capWalk.wordImage ((g.capMap hL hg).junction ((g.capMap hL hg).first r)
        ((g.capMap hL hg).first d)))
      (G.blowUp.revWalk (g.capTrack hL hg r) ++ g.capTrack hL hg d) := by
  by_cases hr : r ∈ (G.capLoops hL).marked
  · rw [← hm hr, junction_self, WalkMap.wordImage_nil]
    exact (pathEquiv_revWalk_self _).symm
  have hrd' : G.SameVertex r.1 d.1 := (IsMonogonSet.sameVertex_iff hL).1 hrd
  have hr' : r.1 ∉ G.marked := fun h => hr (Or.inl h)
  set x := (g.capMap hL hg).first r with hx
  set y := (g.capMap hL hg).first d with hy
  have hxy : x.SameVertex y := Or.inl ⟨rfl, rfl, hrd⟩
  have hxu : ¬ x.IsMarked := fun h => hr h.2
  have hJ : G.blowUp.PathEquiv
      (G.blowUp.revWalk (g.prefixWord r.1 (g.capKeep hL x).2) ++
        g.junction (g.first r.1) (g.first d.1) ++ g.prefixWord d.1 (g.capKeep hL y).2)
      (G.blowUp.revWalk (g.capTrack hL hg r) ++ g.capTrack hL hg d) := by
    have hu : ¬ (g.first r.1).IsMarked := fun h => hr' h.2
    have hs₁ : (g.first r.1).SameVertex (g.first (rep G r.1)) :=
      g.strandSameVertex_symm (g.sameVertex_first_rep r.1)
    have hs₂ : (g.first (rep G r.1)).SameVertex (g.first d.1) :=
      g.strandSameVertex_trans (g.sameVertex_first_rep r.1) (g.sameVertex_first hrd')
    have h := (g.junction_trans hs₁ hs₂ hu).symm
    rw [capTrack, capTrack, revWalk_append, g.revWalk_junction_rep, ← rep_eq_rep hrd' hr']
    refine (((PathEquiv.refl _).append h).append (PathEquiv.refl _)).trans (PathEquiv.of_eq ?_)
    simp only [List.append_assoc]
    rfl
  refine PathEquiv.trans ?_ hJ
  by_cases hn : G.AtLoop L (g.capKeep hL x).over
  · obtain ⟨c, hc, hv⟩ := hn
    obtain ⟨b, hb, M, H, hM, hm₁, hleg⟩ := IsLoopInvariant.exists_marked_anchor hL hg hc
    obtain ⟨lx, ly, j, w₁, w₂⟩ := IsLoopInvariant.inWindow_legs
      (N := 2 * Fintype.card g.Strands + 2 + 1) hL hc hb H hm₁ hleg (Nat.lt_succ_self _)
      (s := x) (t := y) rfl rfl hrd' hv
    refine (IsLoopInvariant.pathEquiv_junction_atLoop hL hg hc hM hleg.1.1 hxy hxu hv ly.1.1
      w₁ w₂).trans ?_
    have hnil : g.junction (g.first r.1) (g.first d.1) = [] := by
      refine g.junction_of_notMem (g.sameVertex_first hrd') ?_
      exact fun h => hL.notMem_marked c hc
        (((lx.isLinked (N := 1) H.next_target 0).1).mem_marked.2 h)
    rw [hnil, List.append_nil]
    refine PathEquiv.symm ((((pathEquiv_prefixWord_leg hL hc lx).revWalk).append
      (pathEquiv_prefixWord_leg hL hc ly)).trans ?_)
    rw [revWalk_loopWord]
    refine (pathEquiv_loopWord_add _ _).trans (PathEquiv.of_eq (congrArg _ ?_))
    exact neg_add_eq_sub _ _
  · have hn' : ¬ G.AtLoop L (g.capKeep hL y).over := fun h => hn ((atLoop_congr
      (((IsLoopInvariant.sameVertex_base_capKeep hL x rfl).symm.trans
        (g.toWalkMap.sameVertex_base hrd')).trans
          (IsLoopInvariant.sameVertex_base_capKeep hL y rfl))).2 h)
    have e₁ : g.capKeep hL x = g.first r.1 := IsLoopInvariant.capKeep_eq_first hL rfl hn
    have e₂ : g.capKeep hL y = g.first d.1 := IsLoopInvariant.capKeep_eq_first hL rfl hn'
    refine (IsLoopInvariant.pathEquiv_junction_of_not_atLoop hL hg hxy hxu hn).trans ?_
    rw [e₁, e₂]
    refine PathEquiv.of_eq ?_
    show _ = G.blowUp.revWalk (g.prefixWord r.1 0) ++ _ ++ g.prefixWord d.1 0
    rw [prefixWord_zero, prefixWord_zero, List.append_nil]
    rfl

/-- The image of a junction inside a word. -/
theorem pathEquiv_prefixWord_step {d : (G.capLoops hL).Dart} {n : ℕ}
    (hn : n + 1 < (g.capLetters hL d).length) :
    G.blowUp.PathEquiv
      (g.prefixWord d.1 (g.capKeep hL ⟨d, ⟨n, by omega⟩⟩).2 ++
        ([Sum.inl (g.capKeep hL ⟨d, ⟨n, by omega⟩⟩).over] : List G.blowUp.Dart) ++
        hL.capWalk.wordImage ((g.capMap hL hg).junctionAt d (n + 1)))
      (g.prefixWord d.1 (g.capKeep hL ⟨d, ⟨n + 1, hn⟩⟩).2) := by
  have D := g.isLetterDeletion_capLetters hL
  set u : (g.capMap hL hg).Strands := ⟨d, ⟨n, Nat.lt_of_succ_lt hn⟩⟩ with hu
  set s : (g.capMap hL hg).Strands := ⟨d, ⟨n + 1, hn⟩⟩ with hs
  show G.blowUp.PathEquiv (g.prefixWord d.1 (g.capKeep hL u).2 ++
    ([Sum.inl (g.capKeep hL u).over] : List G.blowUp.Dart) ++ _)
    (g.prefixWord d.1 (g.capKeep hL s).2)
  have hlt : ((g.capKeep hL u).2 : ℕ) < (g.capKeep hL s).2 :=
    D.keep_lt_of_lt (s := u) (t := s) rfl (Nat.lt_succ_self n)
  have hp : ((g.capKeep hL u).2 : ℕ) + 1 < (g.word d.1).length :=
    lt_of_le_of_lt hlt (g.capKeep hL s).2.2
  set x : (g.capMap hL hg).Strands := (g.capMap hL hg).strandCross s (Nat.succ_ne_zero _) with hxd
  have hxy : x.SameVertex s := (g.capMap hL hg).sameVertex_strandCross _
  have hlen : (g.capLetters hL ((G.capLoops hL).τ d)).length = (g.capLetters hL d).length :=
    (g.capMap hL hg).length_word_reverse d
  have hx0 : (x.2 : ℕ) ≠ 0 := by
    show (g.capLetters hL d).length - (n + 1) ≠ 0
    omega
  have hxu : ¬ x.IsMarked := fun h => hx0 h.1
  rw [(g.capMap hL hg).junctionAt_of_pos (d := d) n.succ_pos hn]
  have hpre : g.prefixWord d.1 ((g.capKeep hL u).2 : ℕ) ++
      ([Sum.inl (g.capKeep hL u).over] : List G.blowUp.Dart) ++
      g.junctionAt d.1 (((g.capKeep hL u).2 : ℕ) + 1) =
      g.prefixWord d.1 (((g.capKeep hL u).2 : ℕ) + 1) :=
    (g.prefixWord_succ (g.capKeep hL u).2.2).symm
  by_cases hloop : G.AtLoop L (g.capKeep hL s).over
  · obtain ⟨c, hc, hv⟩ := hloop
    obtain ⟨b, hb, M, H, hM, hm₁, hleg⟩ := IsLoopInvariant.exists_marked_anchor hL hg hc
    obtain ⟨k, hxv, hk, -, j, w₁, w₂⟩ := IsLoopInvariant.inWindow_segment
      (N := 2 * Fintype.card g.Strands + 2 + 1) hL hc hb H hm₁ hleg (Nat.lt_succ_self _)
      (s := s) (t := x) (Nat.succ_ne_zero _) rfl (by
        show n + 1 + ((g.capLetters hL d).length - (n + 1)) = (g.capLetters hL d).length
        omega) hv
    have hk' : k = g.runLevel c d.1 (((g.capKeep hL u).2 : ℕ) + 1) := hk u rfl rfl
    have hJ := IsLoopInvariant.pathEquiv_junction_atLoop hL hg hc hM hleg.1.1 hxy hxu hxv hv
      w₂ w₁
    have hon : ∀ i (hi : i < ((g.capKeep hL s).2 : ℕ)), ((g.capKeep hL u).2 : ℕ) + 1 ≤ i →
        G.OnLoop L ((g.word d.1)[i]'(hi.trans (g.capKeep hL s).2.2)) := fun i hi hlow =>
      IsLoopInvariant.onLoop_between hL (g := g) (u := u) (t := s) rfl rfl hlow hi
    have hvs : ∀ i (hi : i ≤ ((g.capKeep hL s).2 : ℕ)), ((g.capKeep hL u).2 : ℕ) + 1 ≤ i →
        G.SameVertex c ((g.word d.1)[i]'(hi.trans_lt (g.capKeep hL s).2.2)) := fun i hi hlow =>
      hv.trans (IsLoopInvariant.sameVertex_run (g := g) hL hi (g.capKeep hL s).2.2
        fun l hl hl' => hon l hl (hlow.trans hl')).symm
    have hrun := g.pathEquiv_prefixWord_run (c := c) (hL.notMem_marked c hc) (d := d.1) hlt
      (g.capKeep hL s).2.2 (fun i hi hlow => IsLoopInvariant.eq_or_eq_τ_of_sameVertex hL hc
        (hvs i hi.le hlow) (hon i hi hlow)) fun i hi hlow => hvs i hi (le_of_lt hlow)
    have hnil : g.junctionAt d.1 (((g.capKeep hL u).2 : ℕ) + 1) = [] :=
      g.junctionAt_eq_nil (Nat.succ_pos _) hp fun hm =>
        hL.notMem_marked c hc ((hvs _ hlt le_rfl).mem_marked.2 hm)
    rw [hnil, List.append_nil] at hpre
    refine PathEquiv.trans ?_ hrun.symm
    rw [← hpre, ← hk']
    exact (PathEquiv.refl _).append hJ
  · have heq : ((g.capKeep hL u).2 : ℕ) + 1 = (g.capKeep hL s).2 := by
      refine le_antisymm hlt (not_lt.1 fun hlt' => hloop ?_)
      exact (atLoop_congr (IsLoopInvariant.sameVertex_run (g := g) hL hlt (g.capKeep hL s).2.2
        fun i hi hlow => IsLoopInvariant.onLoop_between hL (g := g) (u := u) (t := s) rfl rfl
          hlow hi)).1 (hL.atLoop_of_onLoop
            (IsLoopInvariant.onLoop_between hL (g := g) (u := u) (t := s) rfl rfl
              (Nat.lt_succ_self _) hlt'))
    have hxv : G.SameVertex (g.capKeep hL x).over (g.capKeep hL s).over := by
      have hv := (IsMonogonSet.sameVertex_iff hL).1 ((g.capMap hL hg).sameVertex_over hxy)
      rwa [show (g.capKeep hL x).over = x.over.1 from D.over_keep x,
        show (g.capKeep hL s).over = s.over.1 from D.over_keep s]
    have hxn : ¬ G.AtLoop L (g.capKeep hL x).over := fun h => hloop ((atLoop_congr hxv).1 h)
    obtain ⟨-, hr⟩ := D.keep_isRev (s := u) (t := x) ⟨rfl, by
      show n + ((g.capLetters hL d).length - (n + 1)) + 1 = (g.capLetters hL d).length
      omega⟩
    have hs0 : ((g.capKeep hL s).2 : ℕ) ≠ 0 := by omega
    have hkx : g.capKeep hL x = g.strandCross (g.capKeep hL s) hs0 := by
      refine strand_ext rfl ?_
      show ((g.capKeep hL x).2 : ℕ) = (g.word d.1).length - (g.capKeep hL s).2
      have hr' : ((g.capKeep hL u).2 : ℕ) + (g.capKeep hL x).2 + 1 = (g.word d.1).length := hr
      omega
    have hJ := IsLoopInvariant.pathEquiv_junction_of_not_atLoop hL hg hxy hxu hxn
    have hat : g.junctionAt d.1 (g.capKeep hL s).2 =
        g.junction (g.capKeep hL x) (g.capKeep hL s) := by
      rw [g.junctionAt_of_pos (d := d.1) (Nat.pos_of_ne_zero hs0) (g.capKeep hL s).2.2, hkx]
      rfl
    rw [show g.prefixWord d.1 (g.capKeep hL s).2 =
      g.prefixWord d.1 (((g.capKeep hL u).2 : ℕ) + 1) from congrArg _ heq.symm, ← hpre]
    refine (PathEquiv.refl _).append ?_
    rw [show g.junctionAt d.1 (((g.capKeep hL u).2 : ℕ) + 1) =
      g.junctionAt d.1 (g.capKeep hL s).2 from congrArg _ heq, hat]
    exact hJ

/-- The inner part of an image. -/
theorem pathEquiv_wordImage_innerWord_cap (d : (G.capLoops hL).Dart) :
    ∀ n (hn : n < (g.capLetters hL d).length),
    G.blowUp.PathEquiv (hL.capWalk.wordImage ((g.capMap hL hg).innerWord d (n + 1)))
      (G.blowUp.revWalk (g.prefixWord d.1 (g.capKeep hL ((g.capMap hL hg).first d)).2) ++
        g.prefixWord d.1 (g.capKeep hL ⟨d, ⟨n, hn⟩⟩).2 ++
        ([Sum.inl (g.capKeep hL ⟨d, ⟨n, hn⟩⟩).over] : List G.blowUp.Dart)) := by
  have letter : ∀ (s : (g.capMap hL hg).Strands),
      hL.capWalk.wordImage ([Sum.inl s.over] : List (G.capLoops hL).blowUp.Dart) =
        ([Sum.inl (g.capKeep hL s).over] : List G.blowUp.Dart) := fun s => by
    show hL.capWalk.word (Sum.inl s.over) ++ [] = _
    rw [List.append_nil]
    exact congrArg (fun e => ([Sum.inl e] : List G.blowUp.Dart))
      ((g.isLetterDeletion_capLetters hL).over_keep s).symm
  intro n
  induction n with
  | zero =>
    intro hn
    rw [(g.capMap hL hg).innerWord_succ (d := d) hn, junctionAt_zero, innerWord,
      List.nil_append, List.nil_append]
    refine PathEquiv.trans (PathEquiv.of_eq (letter ⟨d, ⟨0, hn⟩⟩)) ?_
    exact ((pathEquiv_revWalk_self _).append (PathEquiv.refl _)).symm
  | succ n ih =>
    intro hn
    rw [(g.capMap hL hg).innerWord_succ (d := d) hn, WalkMap.wordImage_append,
      WalkMap.wordImage_append]
    refine ((ih (by omega)).append ((PathEquiv.refl _).append
      (PathEquiv.of_eq (letter ⟨d, ⟨n + 1, hn⟩⟩)))).trans ?_
    rw [← List.append_assoc]
    refine PathEquiv.append ?_ (PathEquiv.refl _)
    have h := (PathEquiv.refl (G.blowUp.revWalk (g.prefixWord d.1
      (g.capKeep hL ((g.capMap hL hg).first d)).2))).append (pathEquiv_prefixWord_step hL hg hn)
    simp only [List.append_assoc] at h ⊢
    exact h

/-- The image of a dart. -/
theorem pathEquiv_wordImage_edgeWord_cap (d : (G.capLoops hL).Dart) :
    G.blowUp.PathEquiv (hL.capWalk.wordImage ((g.capMap hL hg).edgeWord d))
      (G.blowUp.revWalk (g.capTrack hL hg (rep (G.capLoops hL) d)) ++ g.edgeWord d.1 ++
        g.capTrack hL hg (rep (G.capLoops hL) ((G.capLoops hL).τ d))) := by
  have D := g.isLetterDeletion_capLetters hL
  have hlen := List.length_pos_of_ne_nil ((g.capMap hL hg).word_ne_nil d)
  change 0 < (g.capLetters hL d).length at hlen
  obtain ⟨n, hn⟩ : ∃ n, (g.capLetters hL d).length = n + 1 :=
    ⟨(g.capLetters hL d).length - 1, by omega⟩
  set last : (g.capMap hL hg).Strands := ⟨d, ⟨n, show n < (g.capLetters hL d).length by omega⟩⟩
    with hlast
  set P := g.prefixWord d.1 (g.capKeep hL ((g.capMap hL hg).first d)).2 with hP
  set Q := g.prefixWord (G.τ d.1)
    (g.capKeep hL ((g.capMap hL hg).first ((G.capLoops hL).τ d))).2 with hQ
  have hinner : G.blowUp.PathEquiv
      (hL.capWalk.wordImage ((g.capMap hL hg).innerWord d ((g.capMap hL hg).word d).length))
      (G.blowUp.revWalk P ++ g.innerWord d.1 (g.word d.1).length ++ Q) := by
    obtain ⟨-, hr⟩ := D.keep_isRev (s := last) (t := (g.capMap hL hg).first ((G.capLoops hL).τ d))
      ⟨rfl, by
        show n + 0 + 1 = (g.capLetters hL d).length
        omega⟩
    have hr' : ((g.capKeep hL last).2 : ℕ) +
        (g.capKeep hL ((g.capMap hL hg).first ((G.capLoops hL).τ d))).2 + 1 =
          (g.word d.1).length := hr
    rw [show ((g.capMap hL hg).word d).length = n + 1 from hn,
      g.innerWord_length_eq (d := d.1) (g.capKeep hL last).2.2,
      show (g.word d.1).length - (((g.capKeep hL last).2 : ℕ) + 1) =
        (g.capKeep hL ((g.capMap hL hg).first ((G.capLoops hL).τ d))).2 by
          omega]
    refine (pathEquiv_wordImage_innerWord_cap hL hg d n (by omega)).trans ?_
    rw [g.innerWord_succ (d := d.1) (g.capKeep hL last).2.2]
    have h := (PathEquiv.refl (G.blowUp.revWalk P ++ (g.prefixWord d.1 (g.capKeep hL last).2 ++
      ([Sum.inl (g.capKeep hL last).over] : List G.blowUp.Dart)))).append
      (pathEquiv_revWalk_self Q).symm
    simp only [List.append_assoc, List.append_nil, prefixWord] at h ⊢
    exact h
  rw [(g.capMap hL hg).edgeWord_eq, WalkMap.wordImage_append, WalkMap.wordImage_append]
  refine (((pathEquiv_wordImage_junction_tracks hL hg (sameVertex_rep d)
    (fun h => rep_of_mem (rep_mem_marked.1 h))).append hinner).append
      (pathEquiv_wordImage_junction_tracks hL hg (sameVertex_rep ((G.capLoops hL).τ d)).symm
        (fun h => (rep_of_mem h).symm))).trans ?_
  set T := G.blowUp.revWalk (g.capTrack hL hg (rep (G.capLoops hL) d))
  set T' := g.capTrack hL hg (rep (G.capLoops hL) ((G.capLoops hL).τ d))
  rw [g.edgeWord_eq,
    show g.capTrack hL hg d = g.junction (g.first (rep G d.1)) (g.first d.1) ++ P from rfl,
    show g.capTrack hL hg ((G.capLoops hL).τ d) =
      g.junction (g.first (rep G (G.τ d.1))) (g.first (G.τ d.1)) ++ Q from rfl,
    revWalk_append, g.revWalk_junction_rep]
  set J := g.junction (g.first (rep G d.1)) (g.first d.1)
  set J' := g.junction (g.first (G.τ d.1)) (g.first (rep G (G.τ d.1)))
  set I := g.innerWord d.1 (g.word d.1).length
  have h := (((PathEquiv.refl (T ++ J)).append (pathEquiv_self_revWalk P)).append
    (PathEquiv.refl I)).append ((pathEquiv_self_revWalk Q).append (PathEquiv.refl (J' ++ T')))
  simp only [List.append_assoc, List.nil_append] at h ⊢
  exact h

/-- The image of a segment of a circle. -/
theorem pathEquiv_wordImage_segment {gb : WalkMap G.blowUp G.blowUp} (hgw : gb.word = g.blowUpWord)
    {a : (G.capLoops hL).Dart} (ha : a ∈ (G.capLoops hL).marked) :
    G.blowUp.PathEquiv
      (hL.capWalk.wordImage ((g.capMap hL hg).forwardArc ((g.capMap hL hg).first a)
        ((g.capMap hL hg).first ((G.capLoops hL).σ a))))
      (G.blowUp.revWalk (g.capTrack hL hg a) ++
        gb.wordImage (IsMonogonSet.segmentWord (L := L) a.1) ++
        g.capTrack hL hg ((G.capLoops hL).σ a)) := by
  have D := g.isLetterDeletion_capLetters hL
  set a' := (G.capLoops hL).σ a with ha'
  set x := (g.capMap hL hg).first a with hx
  set y := (g.capMap hL hg).first a' with hy
  have hxy : G.SameVertex a.1 a'.1 := sameVertex_skipLoop a.1
  rcases ha with ha | ⟨b₀, hb₀, hva⟩
  · -- an old puncture
    have ha₁ : a'.1 = G.σ a.1 := hL.σ_val_of_marked ha
    have ha'm : a'.1 ∈ G.marked := hxy.mem_marked.1 ha
    have old : ∀ d : (G.capLoops hL).Dart, d.1 ∈ G.marked →
        g.capTrack hL hg d = [] ∧ g.capKeep hL ((g.capMap hL hg).first d) = g.first d.1 := by
      intro d hd
      have hbm := g.base_mem_marked _ hd
      have hn : ¬ G.AtLoop L (g.capKeep hL ((g.capMap hL hg).first d)).over := fun ⟨c, hc, hv⟩ =>
        hL.notMem_marked c hc ((hv.trans
          (IsLoopInvariant.sameVertex_base_capKeep hL _ rfl).symm).mem_marked.2 hbm)
      have e := IsLoopInvariant.capKeep_eq_first hL (t := (g.capMap hL hg).first d) rfl hn
      refine ⟨?_, e⟩
      rw [capTrack, rep_of_mem hd, junction_self, List.nil_append, e]
      exact g.prefixWord_zero _
    obtain ⟨t₁, e₁⟩ := old a ha
    obtain ⟨t₂, e₂⟩ := old a' ha'm
    rw [t₁, t₂, revWalk_nil, List.nil_append, List.append_nil,
      IsMonogonSet.segmentWord_of_marked ha]
    have hseg : gb.wordImage ([Sum.inr (⟨a.1, ha⟩, true)] : List G.blowUp.Dart) =
        g.forwardArc (g.first a.1) (g.first a'.1) := by
      rw [ha₁]
      show gb.word _ ++ [] = _
      rw [List.append_nil, hgw]
      rfl
    rw [hseg, forwardArc_eq, forwardArc_eq, ← e₁, ← e₂]
    have oa : (g.capKeep hL x).over = x.over.1 := D.over_keep x
    have oy : (g.capKeep hL y).over = y.over.1 := D.over_keep y
    have hxm : x.over.1 ∈ G.marked := by
      rw [← oa, show g.capKeep hL x = g.first a.1 from e₁, g.over_first]
      exact g.base_mem_marked _ ha
    refine PathEquiv.of_eq ?_
    rw [hL.wordImage_circleArc_of_marked _ _ hxm, oa]
    congr 1
    by_cases hl : (g.capMap hL hg).lt x y
    · rw [(g.capMap hL hg).arcLen_of_lt hl, g.arcLen_of_lt hl]
    · rw [(g.capMap hL hg).arcLen_of_not_lt hl, g.arcLen_of_not_lt hl, oa, oy,
        hL.steps_eq_of_marked hxm]
      exact (g.capMap hL hg).sameVertex_over
        ((g.capMap hL hg).sameVertex_first (sameVertex_σ a))
  · -- a new puncture
    obtain ⟨c, hc, H⟩ := IsLoopInvariant.exists_isLoopOver hL hg hb₀
    obtain ⟨b, hb, M, H', hM, hm₁, hleg⟩ := IsLoopInvariant.exists_marked_anchor hL hg hc
    obtain rfl : b₀ = b := IsLoopInvariant.eq_of_isLoopOver hL hb₀ hb H H'
    have hvx : G.SameVertex c (g.capKeep hL x).over :=
      (H.sameVertex_base_of hva).trans (IsLoopInvariant.sameVertex_base_capKeep hL x rfl)
    set N := 2 * Fintype.card g.Strands + 2 + 1 with hN
    have hlt : 2 * Fintype.card g.Strands + 2 < N := Nat.lt_succ_self _
    obtain ⟨lx, ly, j, w₁, w₂⟩ := IsLoopInvariant.inWindow_legs (N := N) hL hc hb H hm₁ hleg hlt
      (s := x) (t := y) rfl rfl hxy hvx
    have track : ∀ d : (G.capLoops hL).Dart, G.SameVertex b₀ d.1 →
        g.IsLeg c (g.capKeep hL ((g.capMap hL hg).first d)) →
        G.blowUp.PathEquiv (g.capTrack hL hg d)
          (G.loopWord c (g.runLevel c d.1 (g.capKeep hL ((g.capMap hL hg).first d)).2)) := by
      intro d hd hl
      have hnil : g.junction (g.first (rep G d.1)) (g.first d.1) = [] := by
        refine g.junction_of_notMem (g.sameVertex_first_rep _) ?_
        rw [g.over_first]
        exact fun h => hL.notMem_marked c hc
          ((H.sameVertex_base_of (hd.trans (sameVertex_rep d.1).symm)).mem_marked.2 h)
      rw [capTrack, hnil, List.nil_append]
      exact pathEquiv_prefixWord_leg hL hc hl
    refine (IsLoopInvariant.pathEquiv_forwardArc_atLoop hL hg hc hvx ly.1.1).trans ?_
    refine PathEquiv.symm ((((track a hva lx).revWalk).append (PathEquiv.refl _)).append
      (track a' (hva.trans hxy) ly) |>.trans ?_)
    rw [revWalk_loopWord]
    have e₁ := w₁.copy_eq
    have e₂ := w₂.copy_eq
    have ham : a.1 ∉ G.marked := fun h =>
      hL.notMem_marked b₀ hb₀ (hva.mem_marked.2 h)
    have keeps : ∀ d : (G.capLoops hL).Dart, d.1 = G.σ b₀ →
        g.IsLeg c (g.capKeep hL ((g.capMap hL hg).first d)) →
        g.capKeep hL ((g.capMap hL hg).first d) = g.capKeep hL M := fun d hd hl =>
      hl.ext hleg (hd.trans hm₁.symm)
    by_cases hσ : G.OnLoop L (G.σ a.1)
    · obtain ⟨b', hb', h₁, h₂, h₃⟩ := hL.exists_of_onLoop_σ a.2 hσ
      obtain rfl : b₀ = b' := hL.eq_of_sameVertex b₀ hb₀ b' hb'
        ((hva.trans (h₁ ▸ sameVertex_σ a.1)).trans (hL.sameVertex_τ hb').symm)
      have hy' : g.capKeep hL y = g.capKeep hL M := keeps a' ((if_pos hσ).trans h₃) ly
      have hgb : gb.wordImage (IsMonogonSet.segmentWord (L := L) a.1) = g.edgeWord (G.τ b₀) := by
        rw [hL.segmentWord_wrap hb₀ h₁]
        show gb.word _ ++ [] = _
        rw [List.append_nil, hgw]
        rfl
      rw [hgb]
      refine ((((PathEquiv.refl _).append
        (pathEquiv_edgeWord_loop hL hc hb₀ H hm₁ hleg)).trans (pathEquiv_loopWord_add _ _)).append
          (PathEquiv.refl _)).trans ((pathEquiv_loopWord_add _ _).trans
            (PathEquiv.of_eq (congrArg _ ?_)))
      show -g.runLevel c (g.capKeep hL x).1 (g.capKeep hL x).2 + 1 +
        g.runLevel c (g.capKeep hL y).1 (g.capKeep hL y).2 = _
      change g.runLevel c (g.capKeep hL x).1 _ - _ - _ = _ at e₁
      change g.runLevel c (g.capKeep hL y).1 _ - _ - _ = _ at e₂
      rw [hy'] at e₂ ⊢
      split_ifs at e₁ e₂ ⊢ <;> omega
    · have hgb : gb.wordImage (IsMonogonSet.segmentWord (L := L) a.1) = [] := by
        rw [IsMonogonSet.segmentWord_stay ham hσ]
        rfl
      rw [hgb, List.append_nil]
      refine (pathEquiv_loopWord_add _ _).trans (PathEquiv.of_eq (congrArg _ ?_))
      change g.runLevel c (g.capKeep hL x).1 _ - _ - _ = _ at e₁
      change g.runLevel c (g.capKeep hL y).1 _ - _ - _ = _ at e₂
      show -g.runLevel c (g.capKeep hL x).1 (g.capKeep hL x).2 +
        g.runLevel c (g.capKeep hL y).1 (g.capKeep hL y).2 = _
      have hval : a'.1 = G.σ a.1 := if_neg hσ
      have hne : a.1 ≠ b₀ := fun e => a.2 (Or.inl (e ▸ hb₀))
      have hyM : g.capKeep hL y ≠ g.capKeep hL M := fun e => hne (G.σ.injective
        (hval.symm.trans ((congrArg (fun z : g.Strands => z.1) e).trans hm₁)))
      have hyb : g.blockPos c (g.capKeep hL y) ≠ g.blockPos c (g.capKeep hL M) := fun e =>
        hyM (g.blockPos_injOn (c := c) ly.1.1 hleg.1.1 e)
      by_cases hxM : g.capKeep hL x = g.capKeep hL M
      · rw [hxM] at e₁ ⊢
        split_ifs at e₁ e₂ ⊢ <;> omega
      have hxb : g.blockPos c (g.capKeep hL x) ≠ g.blockPos c (g.capKeep hL M) := fun e =>
        hxM (g.blockPos_injOn (c := c) lx.1.1 hleg.1.1 e)
      have hM1 : M.1.1 = G.σ b₀ := hm₁
      obtain ⟨-, -, j', v₁, v₂⟩ := IsLoopInvariant.inWindow_legs (N := N) hL hc hb₀ H hm₁ hleg
        hlt (s := M) (t := x) hM.1 rfl (hM1 ▸ (sameVertex_σ b₀).symm.trans hva) hleg.1.1
      have hj := v₂.eq w₁
      rw [hj] at v₁
      have hneq : g.capKeep hL x ≠ g.capKeep hL y := fun e => by
        have e' : a.1 = G.σ a.1 := (congrArg (fun z : g.Strands => z.1) e).trans hval
        have hs : G.steps a.1 a.1 = 1 := by
          conv_lhs => arg 3; rw [e']
          exact steps_σ_self _
        have hall : ∀ d, G.SameVertex a.1 d → d = a.1 := fun d hd => by
          have h1 := steps_le_self hd
          have h2 := steps_pos hd
          rw [← pow_steps hd, show G.steps a.1 d = 1 by omega, pow_one, ← e']
        exact hne (hall b₀ hva.symm).symm
      have hbtw : G.Btw (g.capKeep hL M).1 (g.capKeep hL x).1 (g.capKeep hL y).1 := by
        show G.Btw M.1.1 a.1 a'.1
        rw [hM1, hval]
        have hv : G.SameVertex (G.σ b₀) a.1 := (sameVertex_σ b₀).symm.trans hva
        have hxne : G.σ b₀ ≠ a.1 := fun e => hxM (keeps a e.symm lx)
        refine ⟨hv, hv.trans (sameVertex_σ _), hxne, fun e => hne (G.σ.injective e).symm, ?_⟩
        have h1 := steps_lt_self hv hxne
        rw [steps_σ_right hv, Nat.mod_eq_of_lt h1]
        omega
      have key := (g.cyclic_leg_iff (N := N) H.next_target (by omega) hleg lx ly
        hbtw.1 hbtw.2.1 (Ne.symm hxM) (Ne.symm hyM) hneq 0).2 hbtw
      simp only [zero_add] at key
      have hcyc := (InWindow.cyclic_iff (N := N) v₁ w₁ w₂).1 key
      simp only [Cyclic] at hcyc
      split_ifs at e₁ e₂ ⊢ <;> omega

/-- **Shrinking invariant monogons does not change the map up to homotopy.** -/
theorem homotopic_capMap {gb : WalkMap G.blowUp G.blowUp}
    {gb' : WalkMap (G.capLoops hL).blowUp (G.capLoops hL).blowUp} (hgw : gb.word = g.blowUpWord)
    (hgb : gb.base = g.blowUpBase) (hgw' : gb'.word = (g.capMap hL hg).blowUpWord)
    (hgb' : gb'.base = (g.capMap hL hg).blowUpBase) :
    (gb.comp hL.capWalk).Homotopic (hL.capWalk.comp gb') := by
  have hwalk : ∀ d : (G.capLoops hL).Dart, G.blowUp.IsWalk (.inl (g.base (rep G d.1)))
      (g.capTrack hL hg d) (.inl ((g.capMap hL hg).base d).1) := fun d => by
    have h := g.isWalk_junction (g.sameVertex_over (g.sameVertex_first_rep d.1))
    rw [g.over_first, g.over_first] at h
    refine h.append ?_
    have e : ((g.capMap hL hg).base d).1 =
        (g.capKeep hL ((g.capMap hL hg).first d)).over := by
      rw [show (g.capKeep hL ((g.capMap hL hg).first d)).over =
        ((g.capMap hL hg).first d).over.1 from (g.isLetterDeletion_capLetters hL).over_keep _,
        over_first]
    rw [e]
    exact g.isWalk_prefixWord _ _ (g.capKeep hL ((g.capMap hL hg).first d)).2.2
  let c : (G.capLoops hL).blowUp.Dart → List G.blowUp.Dart := fun
    | .inl x => g.capTrack hL hg (rep (G.capLoops hL) x)
    | .inr (a, true) => g.capTrack hL hg a.1
    | .inr (a, false) => g.capTrack hL hg ((G.capLoops hL).σ a.1)
  have hrep : ∀ x : (G.capLoops hL).Dart,
      g.base (rep G (rep (G.capLoops hL) x).1) = g.base (rep G x.1) := fun x => by
    by_cases hx : x ∈ (G.capLoops hL).marked
    · rw [rep_of_mem hx]
    · rw [rep_eq_rep ((IsMonogonSet.sameVertex_iff hL).1 (sameVertex_rep x)) fun h =>
        hx (rep_mem_marked.1 (Or.inl h))]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro z
    show G.blowUp.IsWalk (gb.base (hL.capWalk.base z)) (c z) (hL.capWalk.base (gb'.base z))
    rw [hgb, hgb']
    rcases z with x | ⟨a, _ | _⟩
    · have h := hwalk (rep (G.capLoops hL) x)
      rw [hrep] at h
      exact h
    · exact hwalk ((G.capLoops hL).σ a.1)
    · exact hwalk a.1
  · rintro (x | ⟨a, _ | _⟩)
    · by_cases hx : x ∈ (G.capLoops hL).marked
      · rw [(G.capLoops hL).blowUp_σ_inl hx]
        show g.capTrack hL hg x = g.capTrack hL hg (rep (G.capLoops hL) x)
        rw [rep_of_mem hx]
      · rw [show (G.capLoops hL).blowUp.σ (.inl x) = .inl ((G.capLoops hL).σ x) from dif_neg hx]
        exact congrArg (g.capTrack hL hg) (rep_eq_rep (sameVertex_σ x) hx).symm
    · show g.capTrack hL hg (rep (G.capLoops hL) ((G.capLoops hL).σ a.1)) = _
      rw [rep_of_mem (((G.capLoops hL).σ_mem_marked _).2 a.2)]
    · show g.capTrack hL hg ((G.capLoops hL).σ ((G.capLoops hL).σ⁻¹ a.1)) = _
      rw [show (G.capLoops hL).σ ((G.capLoops hL).σ⁻¹ a.1) = a.1 from
        (G.capLoops hL).σ.apply_symm_apply a.1]
  · intro z
    show G.blowUp.PathEquiv (hL.capWalk.wordImage (gb'.word z))
      (G.blowUp.revWalk (c z) ++ gb.wordImage (hL.capWalk.word z) ++
        c ((G.capLoops hL).blowUp.τ z))
    rw [hgw']
    rcases z with x | ⟨a, _ | _⟩
    · have hgx : gb.wordImage (hL.capWalk.word (.inl x)) = g.edgeWord x.1 := by
        show gb.word _ ++ [] = _
        rw [List.append_nil, hgw]
        rfl
      rw [hgx]
      exact pathEquiv_wordImage_edgeWord_cap hL hg x
    · have h := (pathEquiv_wordImage_segment hL hg hgw a.2).revWalk
      show G.blowUp.PathEquiv (hL.capWalk.wordImage ((G.capLoops hL).blowUp.revWalk _))
        (_ ++ gb.wordImage (G.blowUp.revWalk _) ++ _)
      rw [WalkMap.wordImage_revWalk, WalkMap.wordImage_revWalk]
      simp only [revWalk_append, revWalk_revWalk, ← List.append_assoc] at h
      exact h
    · exact pathEquiv_wordImage_segment hL hg hgw a.2

end FatMap

end FatGraph

end Surface

end
