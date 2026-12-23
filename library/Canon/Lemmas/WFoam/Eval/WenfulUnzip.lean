import Canon.Lemmas.WFoam.Eval.WenfulValue
import Canon.Lemmas.WFoam.Symbol.KeptOps

/-!
# Removing the crossings on an edge with a wen before and after its unzip

When the edge that is unzipped carries a wen, each of its two copies carries one, and every copy
of a crossing on the edge has a passage on one of them. So the unzip of the diagram without the
crossings on the edge is the unzip without crossings on edges or closed components with wens.

## Main results

* `WFoamB.Diagram.exists_removeChords_edgeUnzipFrom`,
  `WFoamB.Diagram.exists_removeChords_discUnzipFrom`.
-/

namespace WFoamB

open Diagram

/-- A copy, outside the doubled edge, of a passage of a crossing with the other passage on the
edge has its other passage on one of the copies of the edge. -/
theorem exists_mem_copies {signs : List Bool} (t : Bool) {w : List Mark} {x x₁ y : Mark}
    {c k : ℕ} (hxc : x.chord = some c) (hxw : x ∉ w) (hx₁ : x₁ ∈ w) (hx₁c : x₁.chord = some c)
    (hy : y ∈ unzipMark signs t w false x) (hyk : y.chord = some k) :
    ∃ z ∈ w.flatMap (unzipMark signs t w false) ++ w.flatMap (unzipMark signs t w true),
      z.chord = some k := by
  rcases ArrowFlow.mark_cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · cases hxc
    rcases ArrowFlow.mark_cases x₁ with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl
    · cases hx₁c
      exact absurd hx₁ hxw
    · cases hx₁c
      have h0 : k = c ∨ k = c + 2 * signs.length := by
        simp only [unzipMark, hx₁, if_true, Bool.false_eq_true, if_false, Nat.add_zero] at hy
        split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
          rcases hy with rfl | rfl <;> cases hyk <;> simp
      rcases h0 with rfl | rfl
      · refine ⟨Mark.under k, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hx₁, ?_⟩), rfl⟩
        simp [unzipMark, hxw]
      · refine ⟨Mark.under (c + 2 * signs.length),
          List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hx₁, ?_⟩), rfl⟩
        simp [unzipMark, hxw]
    · cases hx₁c
  · cases hxc
    rcases ArrowFlow.mark_cases x₁ with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl
    · cases hx₁c
      have h0 : k = c ∨ k = c + signs.length := by
        simp only [unzipMark, hx₁, if_true, Bool.false_eq_true, if_false, Nat.add_zero] at hy
        split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
          rcases hy with rfl | rfl <;> cases hyk <;> simp
      rcases h0 with rfl | rfl
      · refine ⟨Mark.over k, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hx₁, ?_⟩), rfl⟩
        simp [unzipMark, hxw]
      · refine ⟨Mark.over (c + signs.length),
          List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hx₁, ?_⟩), rfl⟩
        simp [unzipMark, hxw]
    · cases hx₁c
      exact absurd hx₁ hxw
    · cases hx₁c
  · cases hxc

namespace Diagram

variable {σ : Type}

/-- The chords without a passage in `w`. -/
def chordsOff (d : Diagram σ) (w : List Mark) : Finset ℕ :=
  (Finset.range d.chords.length).filter fun c => ∀ x ∈ w, x.chord ≠ some c

/-- The chords without a passage in `w` are kept by removing the others. -/
theorem kept_chordsOff {d : Diagram σ} (hd : d.Valid) (w : List Mark) :
    d.kept (chordsOff d w) = d.removeChords (w.filterMap Mark.chord) := by
  rw [removeChords_eq_kept hd]
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  simp [List.mem_filterMap]

/-- The word left on an edge when its chords are removed consists of wens. -/
theorem keep_chordsOff (d : Diagram σ) (w : List Mark) :
    ∀ x ∈ Mark.keep (chordsOff d w) w, x = Mark.wen := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hyw, hyS⟩ := List.mem_filter.1 hy
  rcases ArrowFlow.mark_cases y with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · exact absurd rfl ((Finset.mem_filter.1 (of_decide_eq_true hyS)).2 _ hyw)
  · exact absurd rfl ((Finset.mem_filter.1 (of_decide_eq_true hyS)).2 _ hyw)
  · rfl

/-- Doubling an edge with a wen and joining the copies by `g`, after removing the crossings on
the edge, is doing so and removing crossings with a passage on a word with a wen. -/
theorem exists_removeChords_doubledWith {d : Diagram Bool} (hd : d.Valid) {v : ℕ} {w : List Mark}
    (hw : ∀ x ∈ w, x ∈ d.marks) (hwen : Mark.wen ∈ w)
    (g : List Mark → List Mark → Diagram Bool → Diagram Bool)
    (hg : ∀ (φ : List Mark → List Mark) (cs : List Bool) (wi wo : List Mark) (e : Diagram Bool),
      (∀ u u', φ (u ++ u') = φ u ++ φ u') →
        g (φ wi) (φ wo) (e.reword φ cs) = (g wi wo e).reword φ cs)
    (hgc : ∀ wi wo e, (g wi wo e).chords = e.chords)
    (hgm : ∀ x ∈ (g (doubled v w d).2.1 (doubled v w d).2.2 (doubled v w d).1).marks,
      x ∈ (doubled v w d).2.1 ++ (doubled v w d).2.2 ++ (doubled v w d).1.marks)
    (hgi : ∀ u ∈ [(doubled v w d).2.1, (doubled v w d).2.2],
      ∃ u' ∈ (g (doubled v w d).2.1 (doubled v w d).2.2 (doubled v w d).1).words, u ⊆ u')
    (hv : (compact (g (doubled v w d).2.1 (doubled v w d).2.2 (doubled v w d).1)).Valid) :
    ∃ cs : List ℕ,
      compact (g (doubled v (Mark.keep (chordsOff d w) w) (d.kept (chordsOff d w))).2.1
        (doubled v (Mark.keep (chordsOff d w) w) (d.kept (chordsOff d w))).2.2
        (doubled v (Mark.keep (chordsOff d w) w) (d.kept (chordsOff d w))).1) =
      removeChords cs (compact (g (doubled v w d).2.1 (doubled v w d).2.2 (doubled v w d).1)) ∧
      ∀ c ∈ cs, ∃ u ∈ (compact (g (doubled v w d).2.1 (doubled v w d).2.2
        (doubled v w d).1)).words, Mark.wen ∈ u ∧ ∃ x ∈ u, x.chord = some c := by
  set S := chordsOff d w
  have hS : S ⊆ Finset.range d.chords.length := Finset.filter_subset _ _
  set C := copiesSet 4 d.chords.length S
  set t := d.vertices.getD v true
  set wi := (doubled v w d).2.1
  set wo := (doubled v w d).2.2
  set D := (doubled v w d).1
  set E := g wi wo D
  have hlt : ∀ x ∈ E.marks, ∀ c, x.chord = some c → c < E.chords.length := by
    intro y hy c hc
    obtain ⟨o, x, hx, hxy⟩ := exists_of_mem_doubled hw (hgm y hy)
    have := chord_lt_unzipMark _ _ o (fun k hk => hd.chord_lt hx hk) hxy hc
    simp only [E, hgc, D]
    change c < (d.chords ++ d.chords ++ d.chords ++ d.chords).length
    simp only [List.length_append]
    omega
  have hC : C ⊆ Finset.range E.chords.length := fun k hk => by
    have := (mem_copiesSet.1 hk).1
    simp only [E, hgc, D, Finset.mem_range]
    change k < (d.chords ++ d.chords ++ d.chords ++ d.chords).length
    simp only [List.length_append]
    omega
  have hEC : g (Mark.keep C wi) (Mark.keep C wo) (D.kept C) = E.kept C := by
    unfold Diagram.kept
    rw [hg _ _ _ _ _ (Mark.keep_append C)]
    simp only [E, hgc]
  rw [doubled_kept hd hw hS]
  change ∃ cs : List ℕ, compact (g (Mark.keep C wi) (Mark.keep C wo) (D.kept C)) =
    removeChords cs (compact E) ∧ _
  rw [hEC]
  set U := E.usedChords
  set T := C.biUnion (rankBlock U)
  have hT : compact (E.kept C) = (compact E).kept T := by
    rw [compact_eq_removeChords_nil hlt, compact_eq_removeChords_nil (chord_lt_kept hlt C),
      removeChords_kept hlt hC [] [] (by simp),
      Finset.filter_true_of_mem fun c _ => List.not_mem_nil]
  have hlen : (compact E).chords.length = U.card := by
    rw [compact_eq_kept hlt, chords_kept, length_keptAttrs,
      rank_eq_card fun k hk => (mem_usedChords.1 hk).1]
  have hTs : T ⊆ Finset.range (compact E).chords.length := by
    rw [hlen]
    intro k hk
    rw [show T = (C ∩ U).image (rank U) from biUnion_rankBlock U C] at hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
    exact image_rank_eq_range U ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_inter_right hc)
  refine ⟨(List.range (compact E).chords.length).filter fun k => decide (k ∉ T), ?_, ?_⟩
  · rw [hT, removeChords_eq_kept hv]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_filter, List.mem_range,
      decide_eq_true_eq, not_and, not_not]
    exact ⟨fun h => ⟨Finset.mem_range.1 (hTs h), fun _ => h⟩, fun h => h.2 h.1⟩
  intro c hc
  obtain ⟨hcm, hcT⟩ := List.mem_filter.1 hc
  rw [List.mem_range, hlen] at hcm
  obtain ⟨k, hkU, rfl⟩ := Finset.mem_image.1
    ((image_rank_eq_range U).symm ▸ Finset.mem_range.2 hcm)
  have hkC : k ∉ C := fun h => of_decide_eq_true hcT (by
    rw [show T = (C ∩ U).image (rank U) from biUnion_rankBlock U C]
    exact Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨h, hkU⟩))
  -- a copy of the edge carries a passage of `k`
  obtain ⟨y, hy, hyk⟩ : ∃ y ∈ E.marks, y.chord = some k := by
    rcases (mem_usedChords.1 hkU).2 with h | h <;> exact ⟨_, h, rfl⟩
  obtain ⟨z, hz, hzk⟩ : ∃ z ∈ wi ++ wo, z.chord = some k := by
    rcases List.mem_append.1 (hgm y hy) with h | h
    · exact ⟨y, h, hyk⟩
    rw [show D.marks = d.marks.flatMap (unzipMark d.chords t w false) from
      marks_bindMarks _ d] at h
    obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.1 h
    by_cases hxw : x ∈ w
    · exact ⟨y, List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hxw, hxy⟩), hyk⟩
    obtain ⟨a, ha⟩ : ∃ a, x.chord = some a := by
      rcases ArrowFlow.mark_cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exact absurd hwen hxw
    have han := hd.chord_lt hx ha
    have haS : a ∉ S := fun haS => hkC (mem_copiesSet.2 ⟨?_, ?_⟩)
    · simp only [S, chordsOff, Finset.mem_filter, Finset.mem_range, han, true_and, ne_eq,
        not_forall, not_not] at haS
      obtain ⟨x₁, hx₁, hx₁a⟩ := haS
      exact exists_mem_copies t ha hxw hx₁ hx₁a hxy hyk
    · exact chord_lt_unzipMark _ _ false (fun c hc => hd.chord_lt hx hc) hxy hyk
    · have hmod : k % d.chords.length = a := by
        rcases ArrowFlow.mark_cases x with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
          cases ha
        all_goals
          simp only [unzipMark, Bool.false_eq_true, if_false, Nat.add_zero] at hxy
          split_ifs at hxy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy <;>
            (try rcases hxy with rfl | rfl) <;> cases hyk <;>
            simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt han]
      rwa [hmod]
  obtain ⟨u, hu, hsub, hwu⟩ : ∃ u ∈ E.words, z ∈ u ∧ Mark.wen ∈ u := by
    have hwc : ∀ o, Mark.wen ∈ w.flatMap (unzipMark d.chords t w o) := fun o =>
      List.mem_flatMap.2 ⟨_, hwen, List.mem_singleton_self _⟩
    rcases List.mem_append.1 hz with h | h
    · obtain ⟨u, hu, hs⟩ := hgi wi (by simp)
      exact ⟨u, hu, hs h, hs (hwc false)⟩
    · obtain ⟨u, hu, hs⟩ := hgi wo (by simp)
      exact ⟨u, hu, hs h, hs (hwc true)⟩
  refine ⟨Mark.keep U u, ?_, List.mem_map.2 ⟨Mark.wen, List.mem_filter.2 ⟨hwu, rfl⟩, rfl⟩,
    Mark.map (rank U) z, ?_, ?_⟩
  · rw [compact_eq_kept hlt, Diagram.kept, words_reword]
    exact List.mem_map_of_mem hu
  · refine List.mem_map_of_mem (List.mem_filter.2 ⟨hsub, ?_⟩)
    simp only [Mark.within, hzk, Option.all_some, decide_eq_true_eq]
    exact hkU
  · rcases ArrowFlow.mark_cases z with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl <;> cases hzk <;> rfl

/-- The words of the two copies stay inside words when an edge is unzipped. -/
theorem exists_subset_word_edgeUnzipWith {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) (wi wo : List Mark) :
    ∀ u ∈ [wi, wo], ∃ u' ∈ (edgeUnzipWith v v' wi wo d).words, u ⊆ u' := by
  intro u hu
  unfold edgeUnzipWith
  rw [hs]
  simp only
  set d₁ := d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
    (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s)
  have h0 : u ∈ d₁.words := by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact List.mem_append_left _ List.mem_cons_self
    · rw [List.mem_singleton.1 hu]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨u₁, h₁, s₁⟩ := exists_subset_word_fuse (End.leg v 1) d₁ h0
  obtain ⟨u₂, h₂, s₂⟩ := exists_subset_word_fuse (End.leg v' 1) _ h₁
  obtain ⟨u₃, h₃, s₃⟩ := exists_subset_word_fuse (End.leg v 2) _ h₂
  obtain ⟨u₄, h₄, s₄⟩ := exists_subset_word_fuse (End.leg v' 2) _ h₃
  refine ⟨u₄, ?_, fun x hx => s₄ (s₃ (s₂ (s₁ hx)))⟩
  rw [show ∀ (X : Diagram σ) vs, (X.setVertices vs).words = X.words from fun _ _ => rfl,
    words_mapEnds]
  exact h₄

/-- The words of the two copies stay inside words when a capped edge is unzipped. -/
theorem exists_subset_word_discUnzipWith {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (c : ℕ) (wi wo : List Mark) :
    ∀ u ∈ [wi, wo], ∃ u' ∈ (discUnzipWith v c wi wo d).words, u ⊆ u' := by
  intro u hu
  unfold discUnzipWith
  rw [hs]
  simp only
  set d₁ : Diagram σ := mk d.ends d.vertices (d.caps + 1)
    ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s)
    d.loops d.chords
  have h0 : u ∈ d₁.words := by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact List.mem_append_left _ List.mem_cons_self
    · rw [List.mem_singleton.1 hu]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨u₁, h₁, s₁⟩ := exists_subset_word_fuse (End.leg v 1) d₁ h0
  obtain ⟨u₂, h₂, s₂⟩ := exists_subset_word_fuse (End.leg v 2) _ h₁
  refine ⟨u₂, ?_, fun x hx => s₂ (s₁ hx)⟩
  rw [show ∀ (X : Diagram σ) vs, (X.setVertices vs).words = X.words from fun _ _ => rfl,
    words_mapEnds]
  exact h₂

/-- The unzip of an edge with a wen, after removing the crossings on it, is the unzip without
crossings with a passage on a word with a wen. -/
theorem exists_removeChords_edgeUnzipFrom {d : Diagram Bool} (hd : d.Valid) {v v' : ℕ}
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' d) (hwen : Mark.wen ∈ w) :
    ∃ cs : List ℕ, edgeUnzipFrom v (d.kept (chordsOff d w)) =
      removeChords cs (edgeUnzipFrom v d) ∧
        ∀ c ∈ cs, ∃ u ∈ (edgeUnzipFrom v d).words, Mark.wen ∈ u ∧ ∃ x ∈ u, x.chord = some c := by
  have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
      some (End.leg v 0, (doubled v w d).2.1, End.leg v' 0) := by
    rw [strandFrom_doubled, hs]
    rfl
  have hs' : (d.kept (chordsOff d w)).strandFrom (End.leg v 0) =
      some (End.leg v 0, Mark.keep (chordsOff d w) w, End.leg v' 0) := by
    unfold Diagram.kept
    rw [strandFrom_reword, hs]
    rfl
  have hu' : EdgeUnzippable v v' (d.kept (chordsOff d w)) :=
    (edgeUnzippable_reword _ _ (Mark.wenCount_keep _) v v' d).2 hu
  rw [edgeUnzipFrom_of hs hu, edgeUnzipFrom_of hs' hu']
  exact exists_removeChords_doubledWith hd
    (fun x hx => mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hx) hwen
    (edgeUnzipWith v v') (fun φ cs wi wo e h => edgeUnzipWith_reword φ cs h v v' wi wo e)
    (fun wi wo e => chords_edgeUnzipWith v v' wi wo e)
    (fun x hx => (marks_edgeUnzipWith_perm hs₁ v' _ _).mem_iff.1 (List.mem_append_left _ hx))
    (exists_subset_word_edgeUnzipWith hs₁ v' _ _)
    (edgeUnzipFrom_of hs hu ▸ valid_edgeUnzipFrom hd v)

/-- The disc unzip of an edge with a wen, after removing the crossings on it, is the disc unzip
without crossings with a passage on a word with a wen. -/
theorem exists_removeChords_discUnzipFrom {d : Diagram Bool} (hd : d.Valid) {v c : ℕ}
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) (hwen : Mark.wen ∈ w) :
    ∃ cs : List ℕ, discUnzipFrom v (d.kept (chordsOff d w)) =
      removeChords cs (discUnzipFrom v d) ∧
        ∀ k ∈ cs, ∃ u ∈ (discUnzipFrom v d).words, Mark.wen ∈ u ∧ ∃ x ∈ u, x.chord = some k := by
  have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
      some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
    rw [strandFrom_doubled, hs]
    rfl
  have hs' : (d.kept (chordsOff d w)).strandFrom (End.leg v 0) =
      some (End.leg v 0, Mark.keep (chordsOff d w) w, End.cap c) := by
    unfold Diagram.kept
    rw [strandFrom_reword, hs]
    rfl
  have hu' : DiscUnzippable v c (d.kept (chordsOff d w)) :=
    (discUnzippable_reword _ _ v c d).2 hu
  rw [discUnzipFrom_of hs hu, discUnzipFrom_of hs' hu']
  exact exists_removeChords_doubledWith hd
    (fun x hx => mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hx) hwen
    (discUnzipWith v c) (fun φ cs wi wo e h => discUnzipWith_reword φ cs h v c wi wo e)
    (fun wi wo e => chords_discUnzipWith v c wi wo e)
    (fun x hx => (marks_discUnzipWith_perm hs₁ c _ _).mem_iff.1 (List.mem_append_left _ hx))
    (exists_subset_word_discUnzipWith hs₁ c _ _)
    (discUnzipFrom_of hs hu ▸ valid_discUnzipFrom hd v)

end Diagram

end WFoamB
