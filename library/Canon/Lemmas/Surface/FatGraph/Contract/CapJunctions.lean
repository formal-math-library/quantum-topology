/-
Arcs and junctions of the map without monogons, carried to the blow-up of the given graph.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.CapMap
import Canon.Lemmas.Surface.FatGraph.Contract.CapWalk
import Canon.Lemmas.Surface.FatGraph.Contract.LoopWord

/-!
# Junctions at the new punctures

The map of blown up graphs carries an arc of the circle at the vertex of a monogon to the loop
when it passes it and to nothing otherwise.  So it carries a junction of two strands there to the
power of the loop given by the difference of the copies of their lifts in one window.  Elsewhere
junctions are kept.

## Main results

* `Surface.FatGraph.FatMap.IsLoopInvariant.pathEquiv_forwardArc_atLoop`: arcs at a new puncture.
* `Surface.FatGraph.FatMap.IsLoopInvariant.pathEquiv_junction_atLoop`: junctions at a new
  puncture.
* `Surface.FatGraph.FatMap.IsLoopInvariant.pathEquiv_junction_of_not_atLoop`: junctions elsewhere.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {L : Set G.Dart} {c : G.Dart}

namespace IsMonogonSet

variable (hL : G.IsMonogonSet L)
include hL

omit hL in
theorem loopKey_σ {d : G.Dart} (hd : G.SameVertex c d) :
    G.loopKey c (G.σ d) = (G.loopKey c d + 1) % G.steps c c := by
  simp only [loopKey, steps_σ_right hd, Nat.mod_add_mod]

/-- One segment of the circle at the vertex of a monogon. -/
theorem segmentWord_loopKey (hc : c ∈ L) {a : (G.capLoops hL).Dart}
    (ha : G.SameVertex c a.1) :
    (G.loopKey c a.1 + 2 = G.steps c c ∧ G.loopKey c ((G.capLoops hL).σ a).1 = 1 ∧
      G.σ a.1 = G.τ c ∧ segmentWord (L := L) a.1 = G.loopWord c 1) ∨
    (G.loopKey c ((G.capLoops hL).σ a).1 = G.loopKey c a.1 + 1 ∧ ¬ G.OnLoop L (G.σ a.1) ∧
      segmentWord (L := L) a.1 = G.loopWord c 0) := by
  have ham : a.1 ∉ G.marked := fun h => hL.notMem_marked c hc (ha.mem_marked.2 h)
  obtain ⟨k₁, k₂⟩ := loopKey_ne_of_ne (hL.next_eq c hc) ha
    (fun e => a.2 (Or.inl (e ▸ hc))) (fun e => a.2 (e ▸ onLoop_τ_iff.2 (Or.inl hc)))
  have hnext : G.loopKey c (G.σ a.1) = G.loopKey c a.1 + 1 := by
    rw [loopKey_σ ha, Nat.mod_eq_of_lt k₂]
  by_cases h : G.OnLoop L (G.σ a.1)
  · obtain ⟨c', hc', h₁, h₂, h₃⟩ := hL.exists_of_onLoop_σ a.2 h
    obtain rfl : c = c' := hL.eq_of_sameVertex c hc c' hc'
      ((ha.trans (h₁ ▸ sameVertex_σ a.1)).trans (hL.sameVertex_τ hc').symm)
    have hk := (loopKey_τ (hL.next_eq c hc)).1
    rw [← h₁, hnext] at hk
    refine Or.inl ⟨hk, ?_, h₁, by rw [hL.segmentWord_wrap hc h₁, loopWord_one]⟩
    rw [show ((G.capLoops hL).σ a).1 = G.σ c from (if_pos h).trans h₃,
      loopKey_σ (SameVertex.refl G c), loopKey_self, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr ⟨?_, h, by rw [segmentWord_stay ham h, loopWord_zero]⟩
    rw [show ((G.capLoops hL).σ a).1 = G.σ a.1 from if_neg h, hnext]

/-- An arc of the circle at the vertex of a monogon goes round the loop when it passes it. -/
theorem pathEquiv_circleArc_atLoop (hc : c ∈ L) {x : (G.capLoops hL).Dart}
    (hx : G.SameVertex c x.1) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ (G.capLoops hL).steps x x) :
    G.blowUp.PathEquiv (hL.capWalk.wordImage ((G.capLoops hL).circleArc k x))
      (G.loopWord c
        (if G.loopKey c x.1 < G.loopKey c (((G.capLoops hL).σ ^ k) x).1 then 0 else 1)) := by
  have hxm : x ∈ (G.capLoops hL).marked := Or.inr ⟨c, hc, hx⟩
  have hv : ∀ i, G.SameVertex c (((G.capLoops hL).σ ^ i) x).1 := fun i =>
    hx.trans ((sameVertex_iff hL).1 (sameVertex_σ_pow x i))
  have step : ∀ i, hL.capWalk.wordImage
      ((G.capLoops hL).circleArc 1 (((G.capLoops hL).σ ^ i) x)) =
        segmentWord (L := L) (((G.capLoops hL).σ ^ i) x).1 := fun i => by
    rw [circleArc, dif_pos (pow_mem_marked hxm i)]
    exact List.append_nil _
  induction k with
  | zero => omega
  | succ k ih =>
    have hnext : (((G.capLoops hL).σ ^ (k + 1)) x).1 =
        ((G.capLoops hL).σ (((G.capLoops hL).σ ^ k) x)).1 := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hkey := hL.segmentWord_loopKey hc (hv k)
    have b₁ := loopKey_ne_of_ne (hL.next_eq c hc) (hv (k + 1))
      (fun e => (((G.capLoops hL).σ ^ (k + 1)) x).2 (Or.inl (e ▸ hc)))
      (fun e => (((G.capLoops hL).σ ^ (k + 1)) x).2 (e ▸ onLoop_τ_iff.2 (Or.inl hc)))
    have b₀ := loopKey_ne_of_ne (hL.next_eq c hc) hx
      (fun e => x.2 (Or.inl (e ▸ hc))) (fun e => x.2 (e ▸ onLoop_τ_iff.2 (Or.inl hc)))
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 := step 0
      simp only [pow_zero, Equiv.Perm.one_apply] at h0 hkey hnext ⊢
      rw [hnext] at b₁ ⊢
      rw [h0]
      rcases hkey with ⟨e, e', -, e''⟩ | ⟨e, -, e''⟩
      · rw [e'', if_neg (by omega)]
      · rw [e'', if_pos (by omega)]
    · have ih' := ih hk1 (by omega)
      rw [circleArc_add, WalkMap.wordImage_append, step k]
      have hne : G.loopKey c (((G.capLoops hL).σ ^ k) x).1 ≠ G.loopKey c x.1 := fun e =>
        pow_ne_pow (a := x) (i := 0) (j := k) hk1 (by omega)
          (Subtype.ext (loopKey_injOn (hv k) hx e).symm)
      refine (ih'.append (PathEquiv.refl _)).trans ?_
      rw [hnext] at b₁ ⊢
      rcases hkey with ⟨e, e', -, e''⟩ | ⟨e, -, e''⟩ <;> rw [e'']
      · refine (pathEquiv_loopWord_add _ _).trans (PathEquiv.of_eq ?_)
        congr 1
        split_ifs <;> omega
      · refine (pathEquiv_loopWord_add _ _).trans (PathEquiv.of_eq ?_)
        congr 1
        split_ifs <;> omega

theorem σ_pow_val_of_marked {x : (G.capLoops hL).Dart} (hx : x.1 ∈ G.marked) (k : ℕ) :
    (((G.capLoops hL).σ ^ k) x).1 = (G.σ ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
      hL.σ_val_of_marked (ih ▸ pow_mem_marked hx k), ih]

theorem steps_eq_of_marked {x y : (G.capLoops hL).Dart} (hx : x.1 ∈ G.marked)
    (h : (G.capLoops hL).SameVertex x y) :
    (G.capLoops hL).steps x y = G.steps x.1 y.1 := by
  have h' := (sameVertex_iff hL).1 h
  refine le_antisymm (steps_le (steps_pos h') (Subtype.ext ?_)) (steps_le (steps_pos h) ?_)
  · rw [hL.σ_pow_val_of_marked hx, pow_steps h']
  · rw [← hL.σ_pow_val_of_marked hx, pow_steps h]

/-- An arc at an old puncture is kept. -/
theorem wordImage_circleArc_of_marked : ∀ (k : ℕ) (x : (G.capLoops hL).Dart), x.1 ∈ G.marked →
    hL.capWalk.wordImage ((G.capLoops hL).circleArc k x) = G.circleArc k x.1
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    have hx' : x ∈ (G.capLoops hL).marked := Or.inl hx
    rw [circleArc, dif_pos hx', circleArc, dif_pos hx]
    show segmentWord (L := L) x.1 ++ hL.capWalk.wordImage _ = _
    rw [segmentWord_of_marked hx, wordImage_circleArc_of_marked k _
      (by rw [hL.σ_val_of_marked hx]; exact (G.σ_mem_marked _).2 hx), hL.σ_val_of_marked hx]
    rfl

end IsMonogonSet

namespace FatMap

/-- In a window the anchor lies before exactly the lifts to the copies after its own. -/
theorem InWindow.copy_eq {K : FatGraph} {g : FatMap K G} {m s : g.Strands} {j k : ℤ}
    (h : g.InWindow c m j s k) :
    k - g.runLevel c m.1 m.2 - j = if g.blockPos c s < g.blockPos c m then 1 else 0 := by
  have hP : (0 : ℤ) < g.linePeriod c := by
    have := g.blockPos_lt (c := c) m
    omega
  have bs := g.blockPos_lt (c := c) s
  have bm := g.blockPos_lt (c := c) m
  simp only [InWindow, legHeight, height] at h
  have e : (k - g.runLevel c m.1 m.2 - j) * g.linePeriod c =
      k * g.linePeriod c - g.runLevel c m.1 m.2 * g.linePeriod c - j * g.linePeriod c := by ring
  have e' : (j + 1) * (g.linePeriod c : ℤ) = j * g.linePeriod c + g.linePeriod c := by ring
  generalize k - g.runLevel c m.1 m.2 - j = d at e
  have d₁ : d < 2 := Int.lt_of_mul_lt_mul_right (by omega) hP.le
  have d₂ : -1 < d := Int.lt_of_mul_lt_mul_right (by omega) hP.le
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega)]

namespace IsLoopInvariant

variable {g : FatMap G G} (hL : G.IsMonogonSet L) (hg : g.IsLoopInvariant L)
include hL

/-- Arcs at a new puncture. -/
theorem pathEquiv_forwardArc_atLoop (hc : c ∈ L) {x y : (g.capMap hL hg).Strands}
    (hx : G.SameVertex c (g.capKeep hL x).over) (hy : G.SameVertex c (g.capKeep hL y).over) :
    G.blowUp.PathEquiv (hL.capWalk.wordImage ((g.capMap hL hg).forwardArc x y))
      (G.loopWord c
        (if g.blockPos c (g.capKeep hL x) < g.blockPos c (g.capKeep hL y) then 0 else 1)) := by
  have D := g.isLetterDeletion_capLetters hL
  have ox : (g.capKeep hL x).over = x.over.1 := D.over_keep x
  have oy : (g.capKeep hL y).over = y.over.1 := D.over_keep y
  rw [forwardArc_eq]
  by_cases hl : (g.capMap hL hg).lt x y
  · rw [(g.capMap hL hg).arcLen_of_lt hl, if_pos ((g.lt_iff_blockPos _ _
      (g.lt_over _ _ hl)).1 hl), loopWord_zero]
    exact PathEquiv.refl _
  · have hv : (G.capLoops hL).SameVertex x.over y.over :=
      (IsMonogonSet.sameVertex_iff hL).2 (by rw [← ox, ← oy]; exact hx.symm.trans hy)
    rw [(g.capMap hL hg).arcLen_of_not_lt hl]
    refine (hL.pathEquiv_circleArc_atLoop hc (ox ▸ hx) (steps_pos hv) (steps_le_self hv)).trans
      (PathEquiv.of_eq (congrArg _ (if_congr ?_ rfl rfl)))
    rw [pow_steps hv]
    by_cases ho : x.over = y.over
    · have ho' : (g.capKeep hL x).over = (g.capKeep hL y).over := by rw [ox, oy, ho]
      refine iff_of_false (by rw [ho]; exact _root_.lt_irrefl _) fun h => hl ?_
      exact (g.lt_iff_blockPos _ _ ho').2 h
    · rw [← ox, ← oy]
      refine ⟨fun h => g.blockPos_lt_of_key_lt _ _ h, fun h => lt_of_not_ge fun hle => ?_⟩
      rcases hle.lt_or_eq with k | k
      · exact (g.blockPos_lt_of_key_lt (c := c) _ _ k).not_gt h
      · exact ho (Subtype.ext (by rw [← ox, ← oy]; exact loopKey_injOn hx hy k.symm))

/-- Every monogon has a marked strand of the new map as its anchor. -/
theorem exists_marked_anchor (hc : c ∈ L) : ∃ b ∈ L, ∃ M : (g.capMap hL hg).Strands,
    g.IsLoopOver c b ∧ M.IsMarked ∧ (g.capKeep hL M).1 = G.σ b ∧ g.IsLeg c (g.capKeep hL M) := by
  obtain ⟨b, hb, H⟩ := exists_over_target hL hg hc
  let M : (g.capMap hL hg).Strands := (g.capMap hL hg).first ⟨G.σ b, hL.not_onLoop_σ hb⟩
  refine ⟨b, hb, M, H, ⟨rfl, Or.inr ⟨b, hb, sameVertex_σ b⟩⟩, rfl, isLeg_capKeep hL hc rfl ?_⟩
  exact (H.sameVertex_base_of (sameVertex_σ b)).trans (sameVertex_base_capKeep hL M rfl)

/-- Junctions at a new puncture turn by the change of the copy of the lifts in one window. -/
theorem pathEquiv_junction_atLoop (hc : c ∈ L) {M x y : (g.capMap hL hg).Strands}
    (hM : M.IsMarked) (hMv : G.SameVertex c (g.capKeep hL M).over)
    (hxy : x.SameVertex y) (hxu : ¬ x.IsMarked) (hx : G.SameVertex c (g.capKeep hL x).over)
    (hy : G.SameVertex c (g.capKeep hL y).over) {j k k' : ℤ}
    (hk : g.InWindow c (g.capKeep hL M) j (g.capKeep hL x) k)
    (hk' : g.InWindow c (g.capKeep hL M) j (g.capKeep hL y) k') :
    G.blowUp.PathEquiv (hL.capWalk.wordImage ((g.capMap hL hg).junction x y))
      (G.loopWord c (k' - k)) := by
  have D := g.isLetterDeletion_capLetters hL
  have hmx : (G.capLoops hL).SameVertex M.over x.over := (IsMonogonSet.sameVertex_iff hL).2 (by
    have oM : (g.capKeep hL M).over = M.over.1 := D.over_keep M
    have ox : (g.capKeep hL x).over = x.over.1 := D.over_keep x
    rw [← oM, ← ox]
    exact hMv.symm.trans hx)
  have ne : ∀ {z : (g.capMap hL hg).Strands}, ¬ z.IsMarked →
      G.SameVertex c (g.capKeep hL z).over →
      g.blockPos c (g.capKeep hL z) ≠ g.blockPos c (g.capKeep hL M) := fun {z} hz hzv e =>
    hz (D.keep_injective (g.blockPos_injOn (c := c) hzv hMv e) ▸ hM)
  have nx := ne hxu hx
  have ny := ne (fun h => hxu (((g.capMap hL hg).isMarked_iff_of_sameVertex hxy).2 h)) hy
  refine (hL.capWalk.pathEquiv_wordImage
    ((g.capMap hL hg).pathEquiv_junction hxy hxu hM hmx)).trans ?_
  rw [WalkMap.wordImage_append, WalkMap.wordImage_revWalk]
  refine (((pathEquiv_forwardArc_atLoop hL hg hc hMv hx).revWalk).append
    (pathEquiv_forwardArc_atLoop hL hg hc hMv hy)).trans ?_
  rw [revWalk_loopWord]
  refine (pathEquiv_loopWord_add _ _).trans (PathEquiv.of_eq (congrArg _ ?_))
  have e₁ := hk.copy_eq
  have e₂ := hk'.copy_eq
  split_ifs at e₁ e₂ ⊢ <;> omega

/-- Junctions elsewhere are kept. -/
theorem pathEquiv_junction_of_not_atLoop {x y : (g.capMap hL hg).Strands}
    (hxy : x.SameVertex y) (hxu : ¬ x.IsMarked) (hn : ¬ G.AtLoop L (g.capKeep hL x).over) :
    G.blowUp.PathEquiv (hL.capWalk.wordImage ((g.capMap hL hg).junction x y))
      (g.junction (g.capKeep hL x) (g.capKeep hL y)) := by
  have D := g.isLetterDeletion_capLetters hL
  obtain ⟨hab, h0⟩ := sameVertex_capKeep hL hxy hn
  have hxo : (g.capKeep hL x).over = x.over.1 := D.over_keep x
  have hau : ¬ (g.capKeep hL x).IsMarked := fun h => hxu ⟨h0.1 h.1, Or.inl h.2⟩
  by_cases hm : (g.capKeep hL x).over ∈ G.marked
  swap
  · have hxm : x.over ∉ (G.capLoops hL).marked := fun h =>
      h.elim (fun h => hm (hxo ▸ h)) fun h => hn (hxo ▸ h)
    rw [junction_of_notMem _ hxy hxm, g.junction_of_notMem hab hm]
    exact PathEquiv.refl _
  obtain ⟨md, hmd, hmv⟩ := g.exists_marked_over _ hm
  have hoff : ¬ G.OnLoop L md := hL.not_onLoop_of_marked hmd
  let M : (g.capMap hL hg).Strands := (g.capMap hL hg).first ⟨md, hoff⟩
  have hM : M.IsMarked := ⟨rfl, Or.inl hmd⟩
  have hMv : G.SameVertex (g.capKeep hL M).over (g.capKeep hL x).over :=
    (sameVertex_base_capKeep hL M rfl).symm.trans hmv
  have hMn : ¬ G.AtLoop L (g.capKeep hL M).over := fun h => hn ((atLoop_congr hMv).1 h)
  have hMk : g.capKeep hL M = g.first md := capKeep_eq_first hL rfl hMn
  have arc : ∀ {z : (g.capMap hL hg).Strands},
      G.SameVertex (g.capKeep hL M).over (g.capKeep hL z).over →
      hL.capWalk.wordImage ((g.capMap hL hg).forwardArc M z) =
        g.forwardArc (g.capKeep hL M) (g.capKeep hL z) := fun {z} hz => by
    have oM : (g.capKeep hL M).over = M.over.1 := D.over_keep M
    have oz : (g.capKeep hL z).over = z.over.1 := D.over_keep z
    have hMm : M.over.1 ∈ G.marked := by rw [← oM]; exact hMv.mem_marked.2 hm
    rw [forwardArc_eq, forwardArc_eq, hL.wordImage_circleArc_of_marked _ _ hMm, oM]
    congr 1
    by_cases hl : (g.capMap hL hg).lt M z
    · rw [(g.capMap hL hg).arcLen_of_lt hl, g.arcLen_of_lt hl]
    · rw [(g.capMap hL hg).arcLen_of_not_lt hl, g.arcLen_of_not_lt hl, oM, oz,
        hL.steps_eq_of_marked hMm]
      exact (IsMonogonSet.sameVertex_iff hL).2 (by rw [← oM, ← oz]; exact hz)
  refine (hL.capWalk.pathEquiv_wordImage ((g.capMap hL hg).pathEquiv_junction hxy hxu hM
    ((IsMonogonSet.sameVertex_iff hL).2 (by
      rw [← show (g.capKeep hL M).over = M.over.1 from D.over_keep M, ← hxo]
      exact hMv)))).trans ?_
  rw [WalkMap.wordImage_append, WalkMap.wordImage_revWalk, arc hMv,
    arc (hMv.trans (g.sameVertex_over hab)), hMk]
  exact (g.pathEquiv_junction hab hau (g.isMarked_first hmd) (hMk ▸ hMv)).symm

end IsLoopInvariant

end FatMap

end FatGraph

end Surface

end
