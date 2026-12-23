/-
The fat map with the letters of invariant monogons deleted.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.CapWindow
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# Deleting the letters of monogons

The images of a fat map with the letters of invariant monogons deleted form a fat map of the
graph in which these monogons are shrunk to punctures: the strands which stay over the vertex of
a monogon are joined into lifts in one window each, where they keep their cyclic order and do not
cross.

## Main definitions

* `Surface.FatGraph.FatMap.capMap`: the fat map of the graph without the monogons.

## Main results

* `Surface.FatGraph.FatMap.IsLoopInvariant.exists_window_pair`: joined lifts in one window.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {L : Set G.Dart}

namespace FatMap

namespace IsLoopInvariant

variable {g : FatMap G G} (hL : G.IsMonogonSet L)
include hL

/-- Away from the vertices of monogons the first strand of a dart stays. -/
theorem capKeep_eq_first {t : Strand (g.capLetters hL)} (ht : (t.2 : ℕ) = 0)
    (hn : ¬ G.AtLoop L (g.capKeep hL t).over) : g.capKeep hL t = g.first t.1.1 := by
  refine FatMap.strand_ext rfl ?_
  by_contra hne
  refine hn ((atLoop_congr (sameVertex_base_capKeep hL t ht)).1 ?_)
  rw [← g.over_first]
  refine hL.atLoop_of_onLoop ?_
  by_contra h
  exact (g.isLetterDeletion_capLetters hL).notMem_range_of_first ht (Nat.pos_of_ne_zero hne)
    ⟨⟨_, h⟩, rfl⟩

/-- Away from the vertices of monogons strands at one vertex stay at one vertex. -/
theorem sameVertex_capKeep {s t : Strand (g.capLetters hL)} (h : s.SameVertex t)
    (hn : ¬ G.AtLoop L (g.capKeep hL s).over) :
    (g.capKeep hL s).SameVertex (g.capKeep hL t) ∧
      (((g.capKeep hL s).2 : ℕ) = 0 ↔ (s.2 : ℕ) = 0) := by
  have D := g.isLetterDeletion_capLetters hL
  rcases h with ⟨hs, ht, hv⟩ | ⟨hs, h⟩
  · have hv' : G.SameVertex s.1.1 t.1.1 := (IsMonogonSet.sameVertex_iff hL).1 hv
    have hn' : ¬ G.AtLoop L (g.capKeep hL t).over := fun k => hn ((atLoop_congr
      (((sameVertex_base_capKeep hL s hs).symm.trans (g.toWalkMap.sameVertex_base hv')).trans
        (sameVertex_base_capKeep hL t ht))).2 k)
    rw [capKeep_eq_first hL hs hn, capKeep_eq_first hL ht hn']
    exact ⟨Or.inl ⟨rfl, rfl, hv'⟩, iff_of_true rfl hs⟩
  · have hpos : ((g.capKeep hL s).2 : ℕ) ≠ 0 := fun k => by
      have := D.keep_lt_of_lt (s := ⟨s.1, ⟨0, Nat.zero_lt_of_lt s.2.2⟩⟩) (t := s) rfl
        (Nat.pos_of_ne_zero hs)
      have hk : ((D.keep s).2 : ℕ) = 0 := k
      omega
    rcases h with rfl | ⟨h₁, h₂⟩
    · exact ⟨g.strandSameVertex_refl _, iff_of_false hpos hs⟩
    · refine ⟨Or.inr ⟨hpos, Or.inr ⟨congrArg Subtype.val h₁, ?_⟩⟩, iff_of_false hpos hs⟩
      obtain ⟨⟨d, hd⟩, i, hi⟩ := s
      obtain ⟨d', j⟩ := t
      simp only at h₁ h₂ hs
      subst h₁
      obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
      let u : Strand (g.capLetters hL) := ⟨⟨d, hd⟩, ⟨q, by omega⟩⟩
      obtain ⟨-, hr⟩ := D.keep_isRev (s := u) (t := ⟨(G.capLoops hL).τ ⟨d, hd⟩, j⟩)
        ⟨rfl, by simp only [u]; omega⟩
      have hlt := D.keep_lt_of_lt (s := u) (t := ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩) rfl (Nat.lt_succ_self q)
      have hnext : ((g.capKeep hL u).2 : ℕ) + 1 = (g.capKeep hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩).2 := by
        by_contra hne
        have hloop : ∀ k (hk : k < ((g.capKeep hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩).2 : ℕ)),
            ((g.capKeep hL u).2 : ℕ) + 1 ≤ k →
            G.OnLoop L ((g.word d)[k]'(hk.trans (g.capKeep hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩).2.2)) :=
          fun k hk hlow => onLoop_between (g := g) hL (u := u)
            (t := ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩) rfl rfl hlow hk
        have hle : ((g.capKeep hL u).2 : ℕ) + 1 ≤
            ((g.capKeep hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩).2 : ℕ) := hlt
        exact hn ((atLoop_congr (sameVertex_run (g := g) hL hle _ hloop)).1
          (hL.atLoop_of_onLoop (hloop _ (lt_of_le_of_ne hle hne) le_rfl)))
      show ((g.capKeep hL ⟨⟨d, hd⟩, ⟨q + 1, hi⟩⟩).2 : ℕ) + (g.capKeep hL ⟨_, j⟩).2 = _
      have hr' : ((g.capKeep hL u).2 : ℕ) + (g.capKeep hL ⟨(G.capLoops hL).τ ⟨d, hd⟩, j⟩).2 + 1 =
          (g.word d).length := hr
      rw [← hnext]
      exact (Nat.add_right_comm _ _ _).trans hr'

/-- Over the new graph the cyclic order of strands is the given one. -/
theorem cycBtw_cap_iff {x y z : Strand (g.capLetters hL)} :
    CycBtw (fun s t => g.lt (g.capKeep hL s) (g.capKeep hL t)) x y z ↔
      CycBtw g.lt (g.capKeep hL x) (g.capKeep hL y) (g.capKeep hL z) := by
  simp [CycBtw, (g.isLetterDeletion_capLetters hL).over_keep, IsMonogonSet.btw_iff,
    IsMonogonSet.sameVertex_iff, Subtype.ext_iff]

/-- Strands at one vertex of the new subdivided source over the vertex of a monogon have joined
lifts in one window. -/
theorem exists_window_pair {N : ℕ} [NeZero N] (hN : 2 * Fintype.card g.Strands + 2 < N)
    {b c : G.Dart} (hc : c ∈ L) (hb : b ∈ L) (H : g.IsLoopOver c b) {m : g.Strands}
    (hm : m.1 = G.σ b) (hleg : g.IsLeg c m) {s t : Strand (g.capLetters hL)}
    (h : s.SameVertex t) (hv : G.SameVertex c (g.capKeep hL s).over) :
    G.SameVertex c (g.capKeep hL t).over ∧ ∃ (x y : g.Strands) (k k' j : ℤ),
      x.SameVertex y ∧ G.SameVertex c x.over ∧
      (x = y ∨ ((s.2 : ℕ) = 0 ∧ (t.2 : ℕ) = 0 ∧ x = g.first s.1.1 ∧ y = g.first t.1.1)) ∧
      (∀ n : ℤ, g.IsLinked c (chord (g.capKeep hL s, ((k + n : ℤ) : ZMod N))
          (g.capKeep hL t, ((k' + n : ℤ) : ZMod N)))
        (chord (x, (n : ZMod N)) (y, (n : ZMod N)))) ∧
      g.InWindow c m j (g.capKeep hL s) k ∧ g.InWindow c m j (g.capKeep hL t) k' := by
  rcases h with ⟨hs, ht, hst⟩ | ⟨hs, rfl | ⟨h₁, h₂⟩⟩
  · have hst' : G.SameVertex s.1.1 t.1.1 := (IsMonogonSet.sameVertex_iff hL).1 hst
    obtain ⟨ls, lt', j, w₁, w₂⟩ := inWindow_legs hL hc hb H hm hleg hN hs ht hst' hv
    refine ⟨lt'.1.1, g.first s.1.1, g.first t.1.1, _, _, j, Or.inl ⟨rfl, rfl, hst'⟩,
      (ls.isLinked (N := N) H.next_target 0).1, Or.inr ⟨hs, ht, rfl, rfl⟩, fun n => ?_, w₁, w₂⟩
    push_cast
    rw [add_comm _ (n : ZMod N), add_comm (g.runLevel c t.1.1 _ : ZMod N)]
    exact (ls.isLinked H.next_target _).2.conj (lt'.isLinked H.next_target _).2
  · have hP : (0 : ℤ) < g.linePeriod c := by
      have := g.blockPos_lt (c := c) m
      omega
    refine ⟨hv, g.capKeep hL s, g.capKeep hL s, 0, 0,
      (g.height c (g.capKeep hL s) 0 - g.legHeight c m) / g.linePeriod c,
      g.strandSameVertex_refl _, hv, Or.inl rfl, fun n => ?_, ?_, ?_⟩
    · simp only [chord_self]
      exact IsLinked.refl 0
    all_goals
      have e := Int.mul_ediv_add_emod (g.height c (g.capKeep hL s) 0 - g.legHeight c m)
        (g.linePeriod c)
      have e₁ := Int.emod_nonneg (g.height c (g.capKeep hL s) 0 - g.legHeight c m) hP.ne'
      have e₂ := Int.emod_lt_of_pos (g.height c (g.capKeep hL s) 0 - g.legHeight c m) hP
      unfold InWindow
      rw [add_mul, mul_comm ((g.height c (g.capKeep hL s) 0 - g.legHeight c m) /
        (g.linePeriod c : ℤ))]
      omega
  · obtain ⟨k, hvt, -, hlink, j, w₁, w₂⟩ :=
      inWindow_segment hL hc hb H hm hleg hN hs h₁ h₂ hv
    refine ⟨hvt, g.capKeep hL s, g.capKeep hL s, _, k, j, g.strandSameVertex_refl _, hv,
      Or.inl rfl, fun n => ?_, w₁, w₂⟩
    simp only [chord_self]
    exact hlink n

variable (hg : g.IsLoopInvariant L)
include hg

/-- The new strands at one vertex of the source keep their cyclic order. -/
theorem capLetters_ordered (a b z : Strand (g.capLetters hL)) (ha : (a.2 : ℕ) = 0)
    (hb₀ : (b.2 : ℕ) = 0) (hz : (z.2 : ℕ) = 0) (h : (G.capLoops hL).Btw a.1 b.1 z.1) :
    CycBtw (fun s t => g.lt (g.capKeep hL s) (g.capKeep hL t)) a b z := by
  rw [cycBtw_cap_iff hL]
  have h' := (IsMonogonSet.btw_iff hL).1 h
  by_cases hn : G.AtLoop L (g.capKeep hL a).over
  · obtain ⟨c, hc, hv⟩ := hn
    obtain ⟨b', hb', H⟩ := exists_over_target hL hg hc
    obtain ⟨m, hm, hleg⟩ := H.exists_anchor
    have hN : 2 * Fintype.card g.Strands + 2 < 2 * Fintype.card g.Strands + 2 + 1 :=
      Nat.lt_succ_self _
    obtain ⟨la, lb, j, wa, wb⟩ := inWindow_legs
      (N := 2 * Fintype.card g.Strands + 2 + 1) hL hc hb' H hm hleg hN ha hb₀ h'.1 hv
    obtain ⟨-, lz, j', wa', wz⟩ := inWindow_legs
      (N := 2 * Fintype.card g.Strands + 2 + 1) hL hc hb' H hm hleg hN ha hz h'.2.1 hv
    rw [← wa.eq wa'] at wz
    rw [g.cycBtw_iff_blockPos la.1.1 lb.1.1 lz.1.1,
      ← InWindow.cyclic_iff (N := 2 * Fintype.card g.Strands + 2 + 1) wa wb wz]
    have ne : ∀ {p q : Strand (g.capLetters hL)}, p.1.1 ≠ q.1.1 →
        g.capKeep hL p ≠ g.capKeep hL q := fun hpq e =>
      hpq (congrArg (fun x : g.Strands => x.1) e)
    have key := g.cyclic_leg_iff (N := 2 * Fintype.card g.Strands + 2 + 1) H.next_target
      (by omega) la lb lz h'.1 h'.2.1 (ne h'.ne.1) (ne h'.ne.2.2) (ne h'.ne.2.1) 0
    simp only [zero_add] at key
    exact key.2 h'
  · have e : ∀ {x : Strand (g.capLetters hL)}, (x.2 : ℕ) = 0 → G.SameVertex a.1.1 x.1.1 →
        g.capKeep hL x = g.first x.1.1 := fun {x} hx hax => capKeep_eq_first hL hx fun k => hn
      ((atLoop_congr (((sameVertex_base_capKeep hL a ha).symm.trans
        (g.toWalkMap.sameVertex_base hax)).trans (sameVertex_base_capKeep hL x hx))).2 k)
    rw [e ha (SameVertex.refl _ _), e hb₀ h'.1, e hz h'.2.1]
    exact g.ordered _ _ _ rfl rfl rfl h'

/-- Different vertices of the new subdivided source do not cross. -/
theorem capLetters_noncrossing (a b z d : Strand (g.capLetters hL)) (haz : a.SameVertex z)
    (hbd : b.SameVertex d) (hab : ¬ a.SameVertex b)
    (h₁ : CycBtw (fun s t => g.lt (g.capKeep hL s) (g.capKeep hL t)) a b z) :
    ¬ CycBtw (fun s t => g.lt (g.capKeep hL s) (g.capKeep hL t)) z d a := by
  intro h₂
  rw [cycBtw_cap_iff hL] at h₁ h₂
  obtain ⟨ov₁, ov₂⟩ := g.sameVertex_over_of_cycBtw h₁
  by_cases hn : G.AtLoop L (g.capKeep hL a).over
  · obtain ⟨c, hc, hv⟩ := hn
    obtain ⟨b', hb', H⟩ := exists_over_target hL hg hc
    obtain ⟨m, hm, hleg⟩ := H.exists_anchor
    let N := 2 * Fintype.card g.Strands + 2 + 1
    have hN : 2 * Fintype.card g.Strands + 2 < N := Nat.lt_succ_self _
    obtain ⟨hvz, x, y, k, k', j, hxy, hx, hxy', hlink, wa, wz⟩ :=
      exists_window_pair (N := N) hL hN hc hb' H hm hleg haz hv
    obtain ⟨hvd, x', y', l, l', j', hxy₂, hx', hxy₂', hlink', wb, wd⟩ :=
      exists_window_pair (N := N) hL hN hc hb' H hm hleg hbd (hv.trans ov₁)
    replace wb := wb.shift (j - j')
    replace wd := wd.shift (j - j')
    rw [add_sub_cancel] at wb wd
    rw [g.cycBtw_iff_blockPos hv (hv.trans ov₁) hvz,
      ← InWindow.cyclic_iff (N := N) wa wb wz] at h₁
    rw [g.cycBtw_iff_blockPos hvz hvd hv, ← InWindow.cyclic_iff (N := N) wz wd wa] at h₂
    refine not_cyclic_of_orderPairing _ ?_ h₁ h₂
    have kept : ∀ {p q : Strand (g.capLetters hL)} (u v : ZMod N),
        G.SameVertex c (g.capKeep hL p).over → G.SameVertex c (g.capKeep hL q).over →
        chord (g.capKeep hL p, u) (g.capKeep hL q, v) ∈
          AddSubgroup.closure (g.keptChords N c) := fun {p q} u v hp hq =>
      AddSubgroup.subset_closure ⟨(g.capKeep hL p, u), (g.capKeep hL q, v),
        ⟨hp, fun e => not_onLoop_capKeep hL p
          (Or.inl ((show (g.capKeep hL p).over = c from e).symm ▸ hc)),
          fun e => not_onLoop_capKeep hL p
            ((show (g.capKeep hL p).over = G.τ c from e).symm ▸ onLoop_τ_iff.2 (Or.inl hc))⟩,
        ⟨hq, fun e => not_onLoop_capKeep hL q
          (Or.inl ((show (g.capKeep hL q).over = c from e).symm ▸ hc)),
          fun e => not_onLoop_capKeep hL q
            ((show (g.capKeep hL q).over = G.τ c from e).symm ▸ onLoop_τ_iff.2 (Or.inl hc))⟩, rfl⟩
    have hl := hlink 0
    rw [add_zero, add_zero] at hl
    rw [IsLinked.orderPairing_eq g H.next_target (by omega) hl (hlink' (j - j'))
      (kept _ _ hv hvz) (kept _ _ (hv.trans ov₁) hvd)
      (AddSubgroup.subset_closure ⟨x, y, _, hxy, hx, rfl⟩)
      (AddSubgroup.subset_closure ⟨x', y', _, hxy₂, hx', rfl⟩)]
    rcases hxy' with rfl | ⟨ha, -, rfl, -⟩
    · simp [chord_self]
    rcases hxy₂' with rfl | ⟨hb₀, -, rfl, -⟩
    · simp [chord_self]
    refine g.orderPairing_liftPiece hxy hxy₂ hx hx' _ _ (Or.inr (Or.inl fun k => hab (Or.inl
      ⟨ha, hb₀, (IsMonogonSet.sameVertex_iff hL).2 ?_⟩)))
    rcases k with ⟨-, -, k⟩ | ⟨k, -⟩
    · exact k
    · exact absurd rfl k
  · obtain ⟨k₁, k₁'⟩ := sameVertex_capKeep hL haz hn
    obtain ⟨k₂, k₂'⟩ := sameVertex_capKeep hL hbd fun k => hn ((atLoop_congr ov₁).2 k)
    refine g.noncrossing _ _ _ _ k₁ k₂ (fun hv => ?_) h₁ h₂
    obtain ⟨nab, nbc, nac⟩ := g.ne_of_cycBtw h₁
    rcases hv with ⟨z₁, z₂, hv⟩ | ⟨z₁, hv | ⟨b₁, b₂⟩⟩
    · exact hab (Or.inl ⟨k₁'.1 z₁, k₂'.1 z₂, (IsMonogonSet.sameVertex_iff hL).2 hv⟩)
    · exact nab hv
    rcases k₁ with ⟨z', -⟩ | ⟨-, hv | ⟨c₁, c₂⟩⟩
    · exact z₁ z'
    · exact nac hv
    · exact nbc (FatMap.strand_ext (b₁.trans c₁.symm) (by omega))

/-- The new first letter lies at the given vertex. -/
theorem sameVertex_head_capLetters (x : (G.capLoops hL).Dart) :
    G.SameVertex (g.base x.1) ((g.capLetters hL x).head (capLetters_ne_nil hL hg x)).1 := by
  have h := sameVertex_base_capKeep (g := g) hL
    ⟨x, ⟨0, List.length_pos_of_ne_nil (capLetters_ne_nil hL hg x)⟩⟩ rfl
  rw [(g.isLetterDeletion_capLetters hL).over_keep] at h
  rw [List.head_eq_getElem]
  exact h

theorem atLoop_base {d b : G.Dart} (hb : b ∈ L) (h : G.SameVertex b d) :
    G.AtLoop L (g.base d) := by
  obtain ⟨c, hc, H⟩ := exists_isLoopOver hL hg hb
  exact ⟨c, hc, H.sameVertex_base_of h⟩

end IsLoopInvariant

variable (hL : G.IsMonogonSet L) (g : FatMap G G) (hg : g.IsLoopInvariant L)

/-- The fat map of the graph without the monogons. -/
def capMap : FatMap (G.capLoops hL) (G.capLoops hL) where
  base x := (g.capLetters hL x).head (IsLoopInvariant.capLetters_ne_nil hL hg x)
  word := g.capLetters hL
  base_σ x := (IsMonogonSet.sameVertex_iff hL).2
    (((IsLoopInvariant.sameVertex_head_capLetters hL hg x).symm.trans
      (g.toWalkMap.sameVertex_base (sameVertex_skipLoop (L := L) x.1))).trans
        (IsLoopInvariant.sameVertex_head_capLetters hL hg ((G.capLoops hL).σ x)))
  word_τ x := by
    show ((g.word (G.τ x.1)).filterMap _) = _
    rw [g.word_τ]
    exact IsLoopInvariant.capLetters_revWalk hL (g.word x.1)
  isWalk x := IsLoopInvariant.isWalk_capLetters hL (g.isWalk x.1)
    (IsLoopInvariant.sameVertex_head_capLetters hL hg x).symm
    (IsLoopInvariant.sameVertex_head_capLetters hL hg ((G.capLoops hL).τ x)).symm
  word_ne_nil := IsLoopInvariant.capLetters_ne_nil hL hg
  base_eq _ := rfl
  lt s t := g.lt (g.capKeep hL s) (g.capKeep hL t)
  lt_over s t h := Subtype.ext (by
    rw [← (g.isLetterDeletion_capLetters hL).over_keep,
      ← (g.isLetterDeletion_capLetters hL).over_keep]
    exact g.lt_over _ _ h)
  lt_irrefl _ := g.lt_irrefl _
  lt_trans _ _ _ := g.lt_trans _ _ _
  lt_total s t h hne := g.lt_total _ _
    (by rw [(g.isLetterDeletion_capLetters hL).over_keep,
      (g.isLetterDeletion_capLetters hL).over_keep, h])
    ((g.isLetterDeletion_capLetters hL).keep_injective.ne hne)
  lt_rev s t s' t' hs ht := g.lt_rev _ _ _ _ ((g.isLetterDeletion_capLetters hL).keep_isRev hs)
    ((g.isLetterDeletion_capLetters hL).keep_isRev ht)
  ordered := IsLoopInvariant.capLetters_ordered hL hg
  noncrossing := IsLoopInvariant.capLetters_noncrossing hL hg
  base_mem_marked x hx := by
    have h := IsLoopInvariant.sameVertex_head_capLetters hL hg x
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact Or.inl (h.mem_marked.1 (g.base_mem_marked _ hx))
    · exact Or.inr ((atLoop_congr h).1 (IsLoopInvariant.atLoop_base hL hg hb hx))
  exists_marked_over z hz := by
    rcases hz with hz | ⟨c, hc, hz⟩
    · obtain ⟨d, hd, hv⟩ := g.exists_marked_over z.1 hz
      have hoff : ¬ G.OnLoop L d := fun h => by
        obtain ⟨b, hb, hbd⟩ := hL.atLoop_of_onLoop h
        exact hL.notMem_marked b hb (hbd.mem_marked.2 hd)
      exact ⟨⟨d, hoff⟩, Or.inl hd, (IsMonogonSet.sameVertex_iff hL).2
        ((IsLoopInvariant.sameVertex_head_capLetters hL hg ⟨d, hoff⟩).symm.trans hv)⟩
    · obtain ⟨b, hb, H⟩ := IsLoopInvariant.exists_over_target hL hg hc
      exact ⟨⟨G.σ b, hL.not_onLoop_σ hb⟩, Or.inr ⟨b, hb, sameVertex_σ b⟩,
        (IsMonogonSet.sameVertex_iff hL).2
          ((IsLoopInvariant.sameVertex_head_capLetters hL hg ⟨G.σ b, hL.not_onLoop_σ hb⟩).symm.trans
            ((H.sameVertex_base_of (sameVertex_σ b)).symm.trans hz))⟩
  marked_injective x hx y hy h := by
    have hxy : G.SameVertex (g.base x.1) (g.base y.1) :=
      ((IsLoopInvariant.sameVertex_head_capLetters hL hg x).trans
        ((IsMonogonSet.sameVertex_iff hL).1 h)).trans
          (IsLoopInvariant.sameVertex_head_capLetters hL hg y).symm
    refine (IsMonogonSet.sameVertex_iff hL).2 ?_
    have new : ∀ {p q : G.Dart}, p ∈ G.marked → G.AtLoop L q →
        G.SameVertex (g.base p) (g.base q) → False := fun {p q} hp ⟨b, hb, hq⟩ hpq => by
      obtain ⟨c, hc, hv⟩ := IsLoopInvariant.atLoop_base hL hg hb hq
      exact hL.notMem_marked c hc ((hv.trans hpq.symm).mem_marked.2 (g.base_mem_marked p hp))
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact g.marked_injective _ hx _ hy hxy
    · exact (new hx hy hxy).elim
    · exact (new hy hx hxy.symm).elim
    · obtain ⟨b, hb, hbx⟩ := hx
      obtain ⟨b', hb', hby⟩ := hy
      obtain ⟨c, hc, H⟩ := IsLoopInvariant.exists_isLoopOver hL hg hb
      obtain ⟨c', hc', H'⟩ := IsLoopInvariant.exists_isLoopOver hL hg hb'
      obtain rfl : c = c' := hL.eq_of_sameVertex c hc c' hc'
        (((H.sameVertex_base_of hbx).trans hxy).trans (H'.sameVertex_base_of hby).symm)
      obtain rfl : b = b' := IsLoopInvariant.eq_of_isLoopOver hL hb hb' H H'
      exact hbx.symm.trans hby

end FatMap

end FatGraph

end Surface

end
