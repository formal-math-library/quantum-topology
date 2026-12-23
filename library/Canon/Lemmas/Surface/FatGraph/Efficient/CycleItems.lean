/-
The boundary cycles of a blown up fat graph and their images, as items.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpComp
import Canon.Lemmas.Surface.FatGraph.BlowUpVertices
import Canon.Lemmas.Surface.FatGraph.BoundaryForward
import Canon.Lemmas.Surface.FatGraph.Efficient.Corners
import Canon.Lemmas.Surface.FatGraph.Efficient.ImageItems

/-!
# Images of boundary cycles as items

A boundary cycle of a blown up graph either runs inside a circle, against it, or is the path of
the items of a boundary cycle of the graph.  A representative of a mapping class sends the
latter ones to each other, forwards.

* `Surface.FatGraph.cycleWord_blowUp_inl`: the outer cycles of a blown up graph.
* `Surface.FatGraph.FatMap.pathEquiv_wordImage_cycle`: their images are the items of the strands
  along the cycle.
* `Surface.FatGraph.Represents.exists_cycleItems`: the items of the image of a boundary cycle are
  conjugate to those of a boundary cycle.
-/

noncomputable section

open Classical
open scoped Manifold

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-! ### Boundary cycles -/

/-- The iterates up to a sum. -/
theorem range_map_iterate_add {α : Type*} (F : α → α) (a b : ℕ) (x : α) :
    (List.range (a + b)).map (F^[·] x) =
      (List.range a).map (F^[·] x) ++ (List.range b).map (F^[·] (F^[a] x)) := by
  rw [List.range_add, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, Nat.add_comm, Function.iterate_add_apply]

/-- A boundary cycle is conjugate to the one starting a dart later. -/
theorem pathEquiv_cycleWord_next (d : G.Dart) :
    G.PathEquiv (G.cycleWord d) ([d] ++ G.cycleWord (G.next d) ++ G.revWalk [d]) := by
  set N := G.cyclePeriod d
  have h1 : [d] ++ G.cycleWord (G.next d) = G.cycleWord d ++ [d] := by
    have e1 := range_map_iterate_add G.next 1 N d
    have e2 := range_map_iterate_add G.next N 1 d
    rw [Nat.add_comm, e2, show G.next^[N] d = d from Function.iterate_minimalPeriod] at e1
    simpa [cycleWord, N, (onCycle_self_next d).cyclePeriod_eq] using e1.symm
  rw [h1, List.append_assoc]
  have := (PathEquiv.refl (G.cycleWord d)).append (pathEquiv_self_revWalk [d])
  rw [List.append_nil] at this
  exact this.symm

/-- One boundary cycle gives conjugate paths from all of its darts. -/
theorem OnCycle.exists_conj {d e : G.Dart} (h : G.OnCycle d e) :
    ∃ c, G.PathEquiv (G.cycleWord d) (c ++ G.cycleWord e ++ G.revWalk c) := by
  obtain ⟨n, -, rfl⟩ := h.exists_iterate
  clear h
  induction n with
  | zero => exact ⟨[], by simpa using PathEquiv.refl _⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c ++ [G.next^[n] d], hc.trans ?_⟩
    rw [Function.iterate_succ_apply', revWalk_append]
    refine (((PathEquiv.refl c).append (pathEquiv_cycleWord_next _)).append
      (PathEquiv.refl _)).trans (PathEquiv.of_eq ?_)
    simp only [List.append_assoc]

/-! ### The cycles of a blown up graph -/

theorem blowUp_next_false (x : {d // d ∈ H.marked}) :
    ∃ hm, H.blowUp.next (.inr (x, false)) = .inr (⟨H.σ⁻¹ x.1, hm⟩, false) :=
  ⟨_, rfl⟩

theorem itemsWord_boundaryItem_of_mem {e : H.Dart} (hm : H.τ e ∈ H.marked) :
    H.itemsWord [H.boundaryItem e] = [.inl e, .inr (⟨H.τ e, hm⟩, true)] := by
  rw [itemsWord_cons, boundaryItem, if_pos hm]
  simp only [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, offsetArc_natCast, circleArc, dif_pos hm,
    itemsWord_nil, List.append_nil]

theorem itemsWord_boundaryItem_of_notMem {e : H.Dart} (hm : H.τ e ∉ H.marked) :
    H.itemsWord [H.boundaryItem e] = [.inl e] := by
  rw [itemsWord_cons, boundaryItem, if_neg hm]
  rfl

/-- The items of the first darts of a boundary cycle are the first darts of the cycle in the blown
up graph. -/
theorem range_map_blowUp_next (d : H.Dart) (n : ℕ) :
    (List.range (H.itemsWord (((List.range n).map (H.next^[·] d)).map H.boundaryItem)).length).map
        (H.blowUp.next^[·] (.inl d)) =
      H.itemsWord (((List.range n).map (H.next^[·] d)).map H.boundaryItem) ∧
    H.blowUp.next^[(H.itemsWord (((List.range n).map (H.next^[·] d)).map H.boundaryItem)).length]
        (.inl d) = .inl (H.next^[n] d) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [show ((List.range (n + 1)).map (H.next^[·] d)).map H.boundaryItem =
        ((List.range n).map (H.next^[·] d)).map H.boundaryItem ++ [H.boundaryItem (H.next^[n] d)] by
      simp [List.range_succ], itemsWord_append, List.length_append, Function.iterate_succ_apply']
    generalize H.next^[n] d = e at *
    have hb : (List.range (H.itemsWord [H.boundaryItem e]).length).map
          (H.blowUp.next^[·] (.inl e)) = H.itemsWord [H.boundaryItem e] ∧
        H.blowUp.next^[(H.itemsWord [H.boundaryItem e]).length] (.inl e) = .inl (H.next e) := by
      by_cases hm : H.τ e ∈ H.marked
      · rw [itemsWord_boundaryItem_of_mem hm]
        exact ⟨congrArg₂ List.cons rfl (congrArg (fun y => [y]) (blowUp_next_inl_of_mem hm)),
          congrArg H.blowUp.next (blowUp_next_inl_of_mem hm)⟩
      · rw [itemsWord_boundaryItem_of_notMem hm]
        exact ⟨rfl, blowUp_next_inl_of_notMem hm⟩
    refine ⟨(range_map_iterate_add _ _ _ _).trans (congrArg₂ (· ++ ·) ih1
      ((congrArg (fun y => (List.range _).map (H.blowUp.next^[·] y)) ih2).trans hb.1)), ?_⟩
    rw [Nat.add_comm]
    exact (Function.iterate_add_apply _ _ _ _).trans
      ((congrArg (H.blowUp.next^[_]) ih2).trans hb.2)

theorem mem_itemsWord_boundaryItem {e : H.Dart} {x : H.blowUp.Dart}
    (hx : x ∈ H.itemsWord [H.boundaryItem e]) :
    x = .inl e ∨ ∃ hm, x = .inr (⟨H.τ e, hm⟩, true) := by
  by_cases hm : H.τ e ∈ H.marked
  · rw [itemsWord_boundaryItem_of_mem hm] at hx
    exact (List.mem_cons.1 hx).imp id fun h => ⟨hm, List.mem_singleton.1 h⟩
  · rw [itemsWord_boundaryItem_of_notMem hm] at hx
    exact Or.inl (List.mem_singleton.1 hx)

theorem nodup_itemsWord_cycleWord (d : H.Dart) :
    (H.itemsWord ((H.cycleWord d).map H.boundaryItem)).Nodup := by
  have e : ∀ l : List H.Dart, H.itemsWord (l.map H.boundaryItem) =
      l.flatMap fun e => H.itemsWord [H.boundaryItem e] := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.flatMap_cons, ← ih, ← itemsWord_append]; rfl
  rw [e, List.nodup_flatMap]
  refine ⟨fun a _ => ?_, (nodup_cycleWord d).imp fun {a b} hab x hxa hxb => ?_⟩
  · by_cases hm : H.τ a ∈ H.marked
    · rw [itemsWord_boundaryItem_of_mem hm]
      exact List.nodup_cons.2
        ⟨fun h => Sum.inl_ne_inr (List.mem_singleton.1 h), List.nodup_singleton _⟩
    · rw [itemsWord_boundaryItem_of_notMem hm]
      exact List.nodup_singleton _
  · rcases mem_itemsWord_boundaryItem hxa with rfl | ⟨ha, rfl⟩ <;>
      rcases mem_itemsWord_boundaryItem hxb with h | ⟨hb, h⟩
    · exact hab (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hab ((Function.Involutive.injective H.τ_τ)
        (congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj h))))

/-- The outer cycles of a blown up graph. -/
theorem cycleWord_blowUp_inl (d : H.Dart) :
    H.blowUp.cycleWord (.inl d) = H.itemsWord ((H.cycleWord d).map H.boundaryItem) := by
  obtain ⟨h1, h2⟩ := range_map_blowUp_next d (H.cyclePeriod d)
  rw [show H.next^[H.cyclePeriod d] d = d from Function.iterate_minimalPeriod] at h2
  have hnd := nodup_itemsWord_cycleWord d
  set W := H.itemsWord ((H.cycleWord d).map H.boundaryItem) with hW
  change (List.range W.length).map (H.blowUp.next^[·] (.inl d)) = W at h1
  change H.blowUp.next^[W.length] (.inl d) = .inl d at h2
  rw [← h1] at hnd
  have hpos : 0 < W.length := by
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (cycleWord_ne_nil d)
    rw [hW, ht, List.map_cons, itemsWord_cons]
    exact Nat.succ_pos _
  have hle : H.blowUp.cyclePeriod (.inl d) ≤ W.length :=
    Function.IsPeriodicPt.minimalPeriod_le hpos h2
  have hge : W.length ≤ H.blowUp.cyclePeriod (.inl d) := by
    by_contra hlt
    have h0 := cyclePeriod_pos (G := H.blowUp) (.inl d)
    have := List.inj_on_of_nodup_map hnd (List.mem_range.2 (not_le.1 hlt)) (List.mem_range.2 hpos)
      (Function.iterate_minimalPeriod)
    omega
  change (List.range _).map _ = W
  rw [le_antisymm hle hge]
  exact h1

/-- Cycles inside the circles stay there. -/
theorem OnCycle.blowUp_inner {y y' : H.blowUp.Dart} (h : H.blowUp.OnCycle y y')
    (hy : ∃ x, y = .inr (x, false)) : ∃ x, y' = .inr (x, false) := by
  obtain ⟨n, -, rfl⟩ := h.exists_iterate
  clear h
  induction n with
  | zero => exact hy
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    rw [Function.iterate_succ_apply', hx]
    obtain ⟨hm, e⟩ := blowUp_next_false x
    exact ⟨_, e⟩

/-- The other cycles pass the darts of the graph. -/
theorem exists_onCycle_inl {y : H.blowUp.Dart} (hy : ∀ x, y ≠ .inr (x, false)) :
    ∃ e, H.blowUp.OnCycle y (.inl e) := by
  rcases y with e | ⟨x, _ | _⟩
  · exact ⟨e, onCycle_refl _⟩
  · exact absurd rfl (hy x)
  · exact ⟨H.σ x.1, (onCycle_refl (G := H.blowUp) (.inr (x, true))).next⟩

theorem onCycle_blowUp_inl_iff {d e : H.Dart} :
    H.blowUp.OnCycle (.inl d) (.inl e) ↔ H.OnCycle d e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : @Membership.mem H.blowUp.Dart (List H.blowUp.Dart) _
        (H.blowUp.cycleWord (.inl d)) (.inl e) := mem_cycleWord_iff.2 h
    rw [cycleWord_blowUp_inl, itemsWord] at this
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    rcases List.mem_cons.1 hx with hx | hx
    · rw [Sum.inl.inj hx]
      exact mem_cycleWord_iff.1 ha
    · obtain ⟨b, hb⟩ := mem_offsetArc hx
      exact absurd hb Sum.inl_ne_inr
  · obtain ⟨n, -, rfl⟩ := h.exists_iterate
    rw [← (range_map_blowUp_next d n).2]
    exact onCycle_iterate _ _

/-! ### Items of the strands of a dart -/

namespace FatMap

variable {g : FatMap G H}

theorem IsTight.σ_ne (ht : g.IsTight) {a : G.Dart} (ha : a ∉ G.marked) : G.σ a ≠ a := fun e => by
  have h := ht.two_le_valence ha
  have : G.valence a ≤ 1 := steps_le one_pos (by simpa using e)
  omega

/-- The arc of the key of a turn is the junction. -/
theorem offsetArc_keyOffset_turnKey (g : FatMap G H) {x y : g.Strands} (hxy : x.SameVertex y)
    (hne : x ≠ y) : H.offsetArc x.over (H.keyOffset (x.over, g.turnKey x y)) = g.junction x y := by
  have hv := g.sameVertex_over hxy
  by_cases hm : x.over ∈ H.marked
  swap
  · rw [offsetArc_of_notMem hm, g.junction_of_notMem hxy hm]
  have hle := g.arcLen_le_valence hv.symm
  rw [valence_eq_of_sameVertex hv] at hle
  have hle' := g.arcLen_le_valence hv
  have hM := keyBound_of_mem hm
  rw [junction, if_neg hne, keyOffset, if_pos hm]
  by_cases hf : g.IsFree x y
  · rw [if_pos hf, g.turnKey_of_isFree hm hf, forwardArc_eq]
    simp only
    rw [if_pos hle', offsetArc_natCast]
  · rw [if_neg hf, g.turnKey_of_not_isFree hm hf, forwardArc_eq]
    simp only
    by_cases h0 : g.arcLen y x = 0
    · simp [h0, circleArc]
    · rw [if_neg h0, if_neg (by omega), Nat.cast_sub (by omega),
        show ((H.keyBound x.over : ℤ) - g.arcLen y x) - H.keyBound x.over =
          -(g.arcLen y x : ℤ) by ring, offsetArc_neg_natCast]
      congr 2
      conv_lhs => rw [← g.pow_arcLen hv.symm]
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]

/-- The arc after a strand is the way to the next strand round the vertex at its head. -/
theorem offsetArc_cornerTurn (ht : g.IsTight) (s : g.Strands) :
    H.offsetArc (g.strandRev s).over (H.keyOffset (g.cornerTurn s)) =
      if (g.strandRev s).IsMarked then
        g.forwardArc (g.strandRev s) (g.nextStrand (g.strandRev s))
      else g.junction (g.strandRev s) (g.nextStrand (g.strandRev s)) := by
  unfold cornerTurn
  generalize g.strandRev s = x
  by_cases hx : (x.2 : ℕ) = 0
  · rw [g.eq_first hx]
    generalize x.1 = a
    rw [g.unit_endImage_first, show g.nextStrand (g.first a) = g.first (G.σ a) from g.σ_first a]
    have hd : G.mateDart (a, 1) = G.σ a := mateDart_one a
    have hsv := g.first_sameVertex (sameVertex_σ a)
    by_cases ha : a ∈ G.marked
    · have hm := g.over_mem_marked (g.isMarked_first ha)
      rw [if_pos (g.isMarked_first ha), endImage,
        g.imageKey_of_le (e := (a, 1)) ha (valence_pos a), hd, keyOffset, if_pos hm]
      simp only
      rw [if_pos (g.arcLen_le_valence (g.sameVertex_over hsv)), offsetArc_natCast, forwardArc_eq]
    · rw [if_neg fun h => ha h.2, endImage, g.imageKey_of_notMem (e := (a, 1)) ha, hd]
      exact g.offsetArc_keyOffset_turnKey hsv fun e => ht.σ_ne ha (g.first_injective e).symm
  · rw [if_neg fun h => hx h.1, g.unit_endImage_inner hx]
    exact g.offsetArc_keyOffset_turnKey ((g.subdivision_sameVertex _ _).1 (sameVertex_σ _))
      (g.nextStrand_spec hx).2.1

/-- The items of the strands of a dart read the image of the dart and the turn at its head. -/
theorem itemsWord_strandList (ht : g.IsTight) (e : G.Dart) :
    H.itemsWord ((g.strandList e).map g.strandItem) = g.innerWord e (g.word e).length ++
      if G.τ e ∈ G.marked then g.forwardArc (g.first (G.τ e)) (g.first (G.next e))
      else g.junction (g.first (G.τ e)) (g.first (G.next e)) := by
  have hlen : (g.strandList e).length = (g.word e).length := by simp [strandList]
  have key : ∀ k, (hk : k < (g.word e).length) →
      H.itemsWord (((g.strandList e).take (k + 1)).map g.strandItem) = g.innerWord e (k + 1) ++
        H.offsetArc (g.strandRev ⟨e, ⟨k, hk⟩⟩).over
          (H.keyOffset (g.cornerTurn ⟨e, ⟨k, hk⟩⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append,
        List.map_singleton, itemsWord_cons, itemsWord_nil, List.append_nil, innerWord_succ g hk,
        junctionAt_zero, over_strandRev]
      simp only [strandList, List.getElem_map, List.getElem_finRange]
      rfl
    | succ k ih =>
      intro hk
      have hk' : k < (g.word e).length := by omega
      have hnext : g.nextStrand (g.strandRev ⟨e, ⟨k, hk'⟩⟩) = ⟨e, ⟨k + 1, hk⟩⟩ := by
        refine (dif_neg (show ((g.strandRev ⟨e, ⟨k, hk'⟩⟩).2 : ℕ) ≠ 0 by
          simp only [strandRev]; omega)).trans (strand_ext (G.τ_τ e) ?_)
        simp only [strandCross, strandRev, g.length_word_reverse]
        omega
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, itemsWord_append, ih hk',
        List.map_singleton, itemsWord_cons, itemsWord_nil, List.append_nil, innerWord_succ g hk,
        offsetArc_cornerTurn ht ⟨e, ⟨k, hk'⟩⟩, if_neg fun h => by
          have := h.1
          simp only [strandRev] at this
          omega, hnext, g.junctionAt_of_pos k.succ_pos hk, g.strandCross_eq_strandRev hk,
        over_strandRev]
      simp only [strandList, List.getElem_map, List.getElem_finRange, List.append_assoc]
      rfl
  have hn := List.length_pos_of_ne_nil (g.word_ne_nil e)
  have hrev : g.strandRev ⟨e, ⟨(g.word e).length - 1, by omega⟩⟩ = g.first (G.τ e) :=
    strand_ext rfl (by simp [strandRev, first])
  have h := key ((g.word e).length - 1) (by omega)
  rw [offsetArc_cornerTurn ht, hrev, Nat.sub_add_cancel hn, List.take_of_length_le hlen.le,
    show g.nextStrand (g.first (G.τ e)) = g.first (G.next e) from g.σ_first (G.τ e)] at h
  simpa only [g.isMarked_first_iff] using h

variable (g)

/-- The image of one dart of an outer cycle. -/
theorem pathEquiv_wordImage_block (ht : g.IsTight) {gb : WalkMap G.blowUp H.blowUp}
    (hw : gb.word = g.blowUpWord) (e : G.Dart) :
    H.blowUp.PathEquiv (gb.wordImage (G.itemsWord [G.boundaryItem e]))
      (g.junction (g.first (rep G e)) (g.first e) ++
        H.itemsWord ((g.strandList e).map g.strandItem) ++
        H.blowUp.revWalk (g.junction (g.first (rep G (G.next e))) (g.first (G.next e)))) := by
  have hlast : H.blowUp.revWalk (g.junction (g.first (rep G (G.next e))) (g.first (G.next e))) =
      g.junction (g.first (G.next e)) (g.first (rep G (G.next e))) := g.revWalk_junction_rep _
  rw [itemsWord_strandList ht, hlast]
  by_cases hm : G.τ e ∈ G.marked
  · have hm' : G.next e ∈ G.marked := (G.σ_mem_marked _).2 hm
    rw [itemsWord_boundaryItem_of_mem hm, if_pos hm, rep_of_mem hm', junction_self]
    refine PathEquiv.of_eq ?_
    change gb.word (.inl e) ++ (gb.word (.inr (⟨G.τ e, hm⟩, true)) ++ []) = _
    rw [hw]
    change g.edgeWord e ++ (g.forwardArc (g.first (G.τ e)) (g.first (G.σ (G.τ e))) ++ []) = _
    rw [edgeWord_eq, rep_of_mem hm, junction_self]
    simp [List.append_assoc, next]
  · rw [itemsWord_boundaryItem_of_notMem hm, if_neg hm]
    change H.blowUp.PathEquiv (gb.word (.inl e) ++ []) _
    rw [hw, List.append_nil]
    change H.blowUp.PathEquiv (g.edgeWord e) _
    rw [edgeWord_eq, show rep G (G.next e) = rep G (G.τ e) from
      (rep_eq_rep (sameVertex_σ (G.τ e)) hm).symm]
    simp only [List.append_assoc]
    exact (PathEquiv.refl _).append ((PathEquiv.refl _).append (g.junction_trans
      (g.first_sameVertex (sameVertex_σ _))
      (g.first_sameVertex ((sameVertex_σ _).symm.trans (sameVertex_rep _).symm))
      fun h => hm h.2).symm)

/-- **The image of an outer cycle** is that of the strands along the cycle. -/
theorem pathEquiv_wordImage_cycle (ht : g.IsTight) {gb : WalkMap G.blowUp H.blowUp}
    (hw : gb.word = g.blowUpWord) (d : G.Dart) :
    H.blowUp.PathEquiv (gb.wordImage (G.blowUp.cycleWord (.inl d)))
      (g.junction (g.first (rep G d)) (g.first d) ++
        H.itemsWord ((g.cycleStrands d).map g.strandItem) ++
        H.blowUp.revWalk (g.junction (g.first (rep G d)) (g.first d))) := by
  suffices key : ∀ n, H.blowUp.PathEquiv
      (gb.wordImage (G.itemsWord (((List.range n).map (G.next^[·] d)).map G.boundaryItem)))
      (g.junction (g.first (rep G d)) (g.first d) ++
        H.itemsWord ((((List.range n).map (G.next^[·] d)).flatMap g.strandList).map g.strandItem) ++
        H.blowUp.revWalk
          (g.junction (g.first (rep G (G.next^[n] d))) (g.first (G.next^[n] d)))) by
    have h := key (G.cyclePeriod d)
    rw [show G.next^[G.cyclePeriod d] d = d from Function.iterate_minimalPeriod] at h
    rwa [cycleWord_blowUp_inl]
  intro n
  induction n with
  | zero => simpa using (pathEquiv_self_revWalk _).symm
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, itemsWord_append,
      WalkMap.wordImage_append, List.flatMap_append, List.map_append, itemsWord_append,
      Function.iterate_succ_apply', List.map_singleton, List.map_singleton,
      List.flatMap_singleton]
    refine (ih.append (g.pathEquiv_wordImage_block ht hw _)).trans ?_
    set a := g.junction (g.first (rep G (G.next^[n] d))) (g.first (G.next^[n] d))
    have := (PathEquiv.refl (g.junction (g.first (rep G d)) (g.first d) ++
      H.itemsWord
        ((((List.range n).map (G.next^[·] d)).flatMap g.strandList).map g.strandItem))).append
      ((pathEquiv_revWalk_self a).append (PathEquiv.refl
        (H.itemsWord ((g.strandList (G.next^[n] d)).map g.strandItem) ++
          H.blowUp.revWalk (g.junction (g.first (rep G (G.next (G.next^[n] d))))
            (g.first (G.next (G.next^[n] d)))))))
    simpa [List.append_assoc] using this

/-- The image of a cycle inside a circle runs in a circle. -/
theorem exists_wordImage_inner {gb : WalkMap G.blowUp H.blowUp} (hw : gb.word = g.blowUpWord) :
    ∀ (n : ℕ) (x : {d // d ∈ G.marked}), ∃ K, H.blowUp.PathEquiv
      (gb.wordImage ((List.range n).map (G.blowUp.next^[·] (.inr (x, false)))))
      (H.offsetArc (g.first (G.σ x.1)).over K)
  | 0, x => ⟨0, PathEquiv.refl _⟩
  | n + 1, x => by
    obtain ⟨hm, e⟩ := blowUp_next_false x
    obtain ⟨K, hK⟩ := exists_wordImage_inner hw n ⟨G.σ⁻¹ x.1, hm⟩
    have hv : H.SameVertex (g.first x.1).over (g.first (G.σ x.1)).over :=
      g.sameVertex_over (g.first_sameVertex (sameVertex_σ _))
    set a := g.arcLen (g.first x.1) (g.first (G.σ x.1))
    have hback : (H.σ ^ (-(a : ℤ))) (g.first (G.σ x.1)).over = (g.first x.1).over := by
      rw [← g.pow_arcLen hv, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
        zpow_zero, Equiv.Perm.one_apply]
    refine ⟨-(a : ℤ) + K, ?_⟩
    have e1 : gb.word (.inr (x, false)) = H.offsetArc (g.first (G.σ x.1)).over (-(a : ℤ)) := by
      rw [offsetArc_neg_natCast, hback, hw]
      exact congrArg H.blowUp.revWalk (g.forwardArc_eq _ _)
    rw [show n + 1 = 1 + n from Nat.add_comm n 1]
    refine (PathEquiv.of_eq ((congrArg gb.wordImage
      (range_map_iterate_add G.blowUp.next 1 n (.inr (x, false)))).trans
        (gb.wordImage_append _ _))).trans ?_
    refine PathEquiv.trans ?_ (offsetArc_add _ _ _)
    rw [hback]
    refine PathEquiv.append (PathEquiv.of_eq ((List.append_nil _).trans e1)) ?_
    refine (PathEquiv.of_eq (congrArg
      (fun y => gb.wordImage ((List.range n).map (G.blowUp.next^[·] y))) e)).trans ?_
    rw [show g.first x.1 = g.first (G.σ (G.σ⁻¹ x.1)) by
      rw [show G.σ (G.σ⁻¹ x.1) = x.1 from G.σ.apply_symm_apply x.1]]
    exact hK

end FatMap

/-! ### The cycles of a representative -/

section Represents

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}
  {g : FatMap G G}

/-- **The items of the image of a boundary cycle** of a tight representative are conjugate to
those of a boundary cycle, and every cycle is met once. -/
theorem Represents.exists_cycleItems [PreconnectedSpace S] (h : Represents g f) (ht : g.IsTight) :
    ∃ ρ : G.Dart → G.Dart, (∀ d e, G.OnCycle d e ↔ G.OnCycle (ρ d) (ρ e)) ∧
      (∀ d', ∃ d, G.OnCycle (ρ d) d') ∧
      ∀ d, ∃ c, G.blowUp.PathEquiv (G.itemsWord ((g.cycleStrands d).map g.strandItem))
        (c ++ G.itemsWord ((G.cycleWord (ρ d)).map G.boundaryItem) ++ G.blowUp.revWalk c) := by
  obtain ⟨gb, hw, hb⟩ := g.exists_blowUpMap
  obtain ⟨π, hπ, hsurj, himage⟩ := h.exists_boundaryPerm_forward hw hb
  have houter : ∀ y e, G.blowUp.OnCycle (π y) (.inl e) → ∃ c, G.blowUp.PathEquiv
      (gb.wordImage (G.blowUp.cycleWord y))
      (c ++ G.itemsWord ((G.cycleWord e).map G.boundaryItem) ++ G.blowUp.revWalk c) := by
    intro y e hye
    obtain ⟨w, -, hw'⟩ := himage y
    obtain ⟨c, hc⟩ := hye.exists_conj
    refine ⟨w ++ c, hw'.trans ((((PathEquiv.refl w).append hc).append (PathEquiv.refl _)).trans ?_)⟩
    rw [cycleWord_blowUp_inl, revWalk_append]
    simp only [List.append_assoc]
    exact PathEquiv.refl _
  -- cycles inside circles go to such cycles
  have hin : ∀ y, (∃ x, y = Sum.inr (x, false)) → ∃ x, π y = .inr (x, false) := by
    rintro _ ⟨x, rfl⟩
    by_contra hno
    obtain ⟨e, he⟩ := exists_onCycle_inl fun x' hx' => hno ⟨x', hx'⟩
    obtain ⟨c, hc⟩ := houter _ e he
    obtain ⟨K, hK⟩ := g.exists_wordImage_inner hw (G.blowUp.cyclePeriod (.inr (x, false))) x
    exact not_conj_offsetArc_boundary (fun a ha => ht.σ_ne ha) e _ K c (hK.symm.trans hc)
  have hcancel : ∀ (i : ℕ) y z, G.blowUp.OnCycle (π^[i] y) (π^[i] z) → G.blowUp.OnCycle y z := by
    intro i
    induction i with
    | zero => exact fun y z h => h
    | succ i ih => exact fun y z h => (hπ y z).2 (ih _ _ h)
  -- so the others go to the others
  have hout : ∀ d, ∃ e, G.blowUp.OnCycle (π (.inl d)) (.inl e) := by
    intro d
    refine exists_onCycle_inl fun x hx => ?_
    have hall : ∀ i, ∃ z, π^[i] (π (.inl d)) = .inr (z, false) := fun i => by
      induction i with
      | zero => exact ⟨x, hx⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact hin _ ih
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite fun i => π^[i] (π (.inl d))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm he.symm (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h0 : G.blowUp.OnCycle (π^[i] (π (.inl d))) (π^[i] (π (π^[k] (π (.inl d))))) := by
      generalize π (.inl d) = w at he ⊢
      rw [← Function.iterate_succ_apply' π, ← Function.iterate_add_apply]
      exact ⟨0, (cycleDart_zero _).trans he⟩
    have h1 := hcancel (i + 1) (.inl d) (π^[k] (π (.inl d))) h0
    obtain ⟨z, hz⟩ := h1.symm.blowUp_inner (hall k)
    exact Sum.inl_ne_inr hz
  choose ρ hρ using hout
  refine ⟨ρ, fun d e => ?_, fun d' => ?_, fun d => ?_⟩
  · exact onCycle_blowUp_inl_iff.symm.trans ((hπ _ _).trans (Iff.trans
      ⟨fun h => ((hρ d).symm.trans h).trans (hρ e),
        fun h => ((hρ d).trans h).trans (hρ e).symm⟩ onCycle_blowUp_inl_iff))
  · obtain ⟨y, hy⟩ := hsurj (.inl d')
    obtain ⟨d, hd⟩ := exists_onCycle_inl (y := y) fun x hx => by
      obtain ⟨z, hz⟩ := hy.blowUp_inner (hin y ⟨x, hx⟩)
      exact Sum.inl_ne_inr hz
    exact ⟨d, onCycle_blowUp_inl_iff.1 (((hρ d).symm.trans ((hπ _ _).1 hd).symm).trans hy)⟩
  · obtain ⟨c, hc⟩ := houter _ _ (hρ d)
    set a := g.junction (g.first (FatMap.rep G d)) (g.first d)
    refine ⟨G.blowUp.revWalk a ++ c, ?_⟩
    have h1 := ((PathEquiv.refl (G.blowUp.revWalk a)).append
      ((g.pathEquiv_wordImage_cycle ht hw d).symm.trans hc)).append (PathEquiv.refl a)
    have h2 := (((pathEquiv_revWalk_self a).append
      (PathEquiv.refl (G.itemsWord ((g.cycleStrands d).map g.strandItem)))).append
      (pathEquiv_revWalk_self a)).symm
    simp only [List.append_assoc, List.nil_append, List.append_nil, revWalk_append,
      revWalk_revWalk] at h1 h2 ⊢
    exact h2.trans h1

end Represents

end FatGraph

end Surface

end
