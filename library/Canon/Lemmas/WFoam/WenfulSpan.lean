import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.SameOps

/-!
# The arrow diagrams with a wen and an arrow end on one word

In an arrow diagram on an orientable foam skeleton there are no wens, but the congruence of
`WFoamB.wTFo` ranges over diagrams with wens. The combinations of the arrow diagrams in which
some edge or closed component carries both a wen and an arrow end
(`WFoamB.Diagram.MarkedWenful`) form a subspace `WFoamB.ArrowSpace.wenfulSpan` of the space of
arrow diagrams that is kept by the disjoint union with anything
(`WFoamB.ArrowSpace.juxt_mem_wenfulSpan_left`, `WFoamB.ArrowSpace.juxt_mem_wenfulSpan_right`),
by the wiring diagrams and by the auxiliary operations
(`WFoamB.ArrowSpace.aux_mem_wenfulSpan`): no operation separates a wen from all arrow ends of
its word without sending the diagram to zero.

The subspace divided out is homogeneous for the skeleta of orientable foams
(`WFoamB.ArrowSpace.filter_skeleton_mem_ideal`), and diagrams with such a skeleton have no
wens, so this subspace meets the arrow diagrams on a skeleton of orientable foams only in zero
(`WFoamB.ArrowSpace.eq_zero_of_mem_part_of_mem_wenfulSpan`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- Some edge or closed component of the diagram carries both a wen and another mark. -/
def MarkedWenful (d : Diagram σ) : Prop :=
  ∃ w ∈ d.words, Mark.wen ∈ w ∧ ∃ x ∈ w, x ≠ Mark.wen

/-- A diagram whose words contain all those of a diagram with a wen and another mark on one
word has such a word. -/
theorem MarkedWenful.of_subset {τ : Type} {d : Diagram σ} {e : Diagram τ}
    (h : d.MarkedWenful) (he : ∀ w ∈ d.words, ∃ w' ∈ e.words, w ⊆ w') : e.MarkedWenful := by
  obtain ⟨w, hw, hwen, x, hx, hne⟩ := h
  obtain ⟨w', hw', hsub⟩ := he w hw
  exact ⟨w', hw', hsub hwen, x, hsub hx, hne⟩

/-- Renaming the chords keeps a wen and another mark on one word. -/
theorem MarkedWenful.mapMarks {d : Diagram σ} (h : d.MarkedWenful) (f : ℕ → ℕ) :
    (d.mapMarks (Mark.map f)).MarkedWenful := by
  obtain ⟨w, hw, hwen, x, hx, hne⟩ := h
  refine ⟨w.map (Mark.map f), ?_, List.mem_map.2 ⟨_, hwen, rfl⟩, _, List.mem_map_of_mem hx,
    fun e => hne ((Mark.map_eq_wen f x).1 e)⟩
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    exact List.mem_append_left _
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨w, hw, rfl⟩)

/-- A disjoint union with a diagram with a wen and another mark on one word has such a
word. -/
theorem markedWenful_juxt {a b : Diagram σ} (h : a.MarkedWenful ∨ b.MarkedWenful) :
    (juxt a b).MarkedWenful := by
  rcases h with h | h
  · refine h.of_subset fun w hw => ⟨w, ?_, fun _ hx => hx⟩
    simp only [words, juxt, strands_mk, loops_mk, List.mem_append, List.map_append] at hw ⊢
    exact hw.imp Or.inl Or.inl
  · refine (h.mapMarks (· + a.chords.length)).of_subset fun w hw => ⟨w, ?_, fun _ hx => hx⟩
    simp only [words, juxt, Diagram.mapMarks, setStrands, setLoops, strands_mk, loops_mk,
      List.mem_append, List.map_append, List.map_map, Function.comp_def] at hw ⊢
    exact hw.imp Or.inr Or.inr

/-- Joining two edges keeps every word inside a word. -/
theorem exists_subset_word_fuse (ε : End) (d : Diagram σ) {w : List Mark} (hw : w ∈ d.words) :
    ∃ w' ∈ (fuse ε d).words, w ⊆ w' := by
  cases hx : d.strandInto ε with
  | none => exact ⟨w, by rwa [fuse_of_strandInto_eq_none hx], fun _ h => h⟩
  | some x =>
    cases hy : d.strandFrom ε with
    | none => exact ⟨w, by rwa [fuse_of_strandFrom_eq_none hy], fun _ h => h⟩
    | some y =>
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
        by_cases hxy : x = y
        · subst hxy
          rw [fuse_of_eq hx hy]
          by_cases hsx : s = x
          · subst hsx
            exact ⟨s.2.1, List.mem_append_right _ List.mem_cons_self, fun _ h => h⟩
          · exact ⟨s.2.1, List.mem_append_left _
              (List.mem_map.2 ⟨s, (List.mem_erase_of_ne hsx).2 hs, rfl⟩), fun _ h => h⟩
        · rw [fuse_of_ne hx hy hxy]
          by_cases hsx : s = x
          · subst hsx
            exact ⟨s.2.1 ++ y.2.1, List.mem_append_left _
              (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩), List.subset_append_left _ _⟩
          · by_cases hsy : s = y
            · subst hsy
              exact ⟨x.2.1 ++ s.2.1, List.mem_append_left _
                (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩), List.subset_append_right _ _⟩
            · exact ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_cons_of_mem _
                ((List.mem_erase_of_ne hsy).2 ((List.mem_erase_of_ne hsx).2 hs)), rfl⟩),
                fun _ h => h⟩
      · by_cases hxy : x = y
        · subst hxy
          rw [fuse_of_eq hx hy]
          exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), fun _ h => h⟩
        · rw [fuse_of_ne hx hy hxy]
          exact ⟨w, List.mem_append_right _ hw, fun _ h => h⟩

/-- Joining two edges keeps a wen and another mark on one word. -/
theorem MarkedWenful.fuse {d : Diagram σ} (h : d.MarkedWenful) (ε : End) :
    (fuse ε d).MarkedWenful :=
  h.of_subset fun _ hw => exists_subset_word_fuse ε d hw

/-- Renaming the ends keeps a wen and another mark on one word. -/
theorem MarkedWenful.mapEnds {d : Diagram σ} (h : d.MarkedWenful) (f : End → End) :
    (d.mapEnds f).MarkedWenful := by
  unfold MarkedWenful
  rw [words_mapEnds]
  exact h

/-- Changing the types of the vertices keeps a wen and another mark on one word. -/
theorem MarkedWenful.setVertices {d : Diagram σ} (h : d.MarkedWenful) (vs : List Bool) :
    (d.setVertices vs).MarkedWenful :=
  h

/-- Changing the number of tangle ends keeps a wen and another mark on one word. -/
theorem MarkedWenful.setEnds {d : Diagram σ} (h : d.MarkedWenful) (n : ℕ) :
    (d.setEnds n).MarkedWenful :=
  h

/-- Changing the chords keeps a wen and another mark on one word. -/
theorem MarkedWenful.setChords {τ : Type} {d : Diagram σ} (h : d.MarkedWenful) (cs : List τ) :
    (d.setChords cs).MarkedWenful :=
  h

/-- Gluing two tangle ends keeps a wen and another mark on one word. -/
theorem MarkedWenful.contract {d : Diagram σ} (h : d.MarkedWenful) (i j : ℕ) :
    (contract i j d).MarkedWenful := by
  unfold Diagram.contract
  split_ifs
  · exact (((h.mapEnds _).fuse _).mapEnds _).setEnds _
  · exact h

/-- Gluing the last tangle ends in pairs keeps a wen and another mark on one word. -/
theorem MarkedWenful.contractLast {d : Diagram σ} (h : d.MarkedWenful) (n m : ℕ) :
    (contractLast n m d).MarkedWenful := by
  induction m generalizing d with
  | zero => exact h
  | succ m ih => exact ih (h.contract _ _)

/-- The action of a wiring diagram keeps a wen and another mark on one word. -/
theorem MarkedWenful.rewire {d : Diagram σ} (h : d.MarkedWenful) {ins : List (List Bool)}
    {out : List Bool} (W : WiringDiagram ins out) : (rewire W d).MarkedWenful := by
  unfold Diagram.rewire
  split_ifs
  · exact (markedWenful_juxt (Or.inr h)).contractLast _ _
  · exact h

/-- The orientation switch keeps a wen and another mark on one word. -/
theorem MarkedWenful.switch {d : Diagram σ} (h : d.MarkedWenful) (flip : σ → σ) (ε : End) :
    (d.switch flip ε).MarkedWenful := by
  have hW : ∀ (L : List Strand) (cs : List σ),
      ((d.setStrands L).setChords cs).words = L.map (fun t => t.2.1) ++ d.loops := fun _ _ => rfl
  unfold Diagram.switch
  cases d.strandAt ε with
  | none => exact h
  | some s =>
    refine h.of_subset fun w hw => ?_
    simp only [hW]
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
      refine ⟨_, List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩), ?_⟩
      by_cases e : t = s
      · subst e
        intro x hx
        simp only [if_true]
        exact List.mem_reverse.2 hx
      · simp only [if_neg e]
        exact fun _ hx => hx
    · exact ⟨w, List.mem_append_right _ hw, fun _ hx => hx⟩

/-- Removing a long strand without arrow ends keeps a wen and another mark on one word. -/
theorem MarkedWenful.delete {d : Diagram σ} (h : d.MarkedWenful) (ε : End)
    (hw : ∀ s, d.strandAt ε = some s → ∀ x ∈ s.2.1, x = Mark.wen) :
    (d.delete ε).MarkedWenful := by
  unfold Diagram.delete
  split
  · next i w j hs =>
    split_ifs
    · have hwens : ∀ x ∈ w, x = Mark.wen := hw _ hs
      have hcs : w.filterMap Mark.chord = [] :=
        List.filterMap_eq_nil_iff.2 fun x hx => by rw [hwens x hx]; rfl
      refine MarkedWenful.setEnds (MarkedWenful.mapEnds ?_ _) _
      rw [hcs]
      obtain ⟨u, hu, hwen, x, hx, hne⟩ := h
      unfold Diagram.removeChords Diagram.compact
      refine MarkedWenful.setChords (MarkedWenful.mapMarks ?_ _) _
      refine ⟨u, ?_, hwen, x, hx, hne⟩
      simp only [words, setStrands, setLoops, strands_mk, loops_mk, List.mem_append,
        List.mem_map, List.not_mem_nil, IsEmpty.forall_iff, implies_true, decide_true,
        List.filter_true, List.map_id'] at hu ⊢
      rcases hu with ⟨t, ht, rfl⟩ | hu
      · refine Or.inl ⟨t, (List.mem_erase_of_ne ?_).2 ht, rfl⟩
        rintro rfl
        exact hne (hwens x hx)
      · exact Or.inr hu
    · exact h
  · exact h
  · exact h
  · exact h

/-- A distribution of the arrow ends of a word with a wen and an arrow end has such a part. -/
theorem exists_wenful_of_mem_splitWord {w : List Mark} {p : List Mark × List Mark}
    (hp : p ∈ ArrowOp.splitWord w) (hwen : Mark.wen ∈ w) {x : Mark} (hx : x ∈ w) :
    (Mark.wen ∈ p.1 ∧ x ∈ p.1) ∨ (Mark.wen ∈ p.2 ∧ x ∈ p.2) := by
  have hc := ArrowFlow.wenCount_of_mem_splitWord hp
  have hpos : 0 < wenCount w := List.count_pos_iff.2 hwen
  have h1 : Mark.wen ∈ p.1 := List.count_pos_iff.1 (by rw [← hc.1] at hpos; exact hpos)
  have h2 : Mark.wen ∈ p.2 := List.count_pos_iff.1 (by rw [← hc.2] at hpos; exact hpos)
  exact ((ArrowOp.mem_of_mem_splitWord hp x).2 hx).imp (⟨h1, ·⟩) (⟨h2, ·⟩)

/-- Replacing an edge by edges with the parts of a distribution of its arrow ends keeps a wen
and an arrow end on one word. -/
theorem MarkedWenful.of_splitWord {d : Diagram σ} (h : d.MarkedWenful) {s : Strand}
    {p : List Mark × List Mark} (hp : p ∈ ArrowOp.splitWord s.2.1) {e : Diagram σ}
    (hs : ∀ t ∈ d.strands, t ≠ s → t.2.1 ∈ e.words) (hl : ∀ w ∈ d.loops, w ∈ e.words)
    (h1 : p.1 ∈ e.words) (h2 : p.2 ∈ e.words) : e.MarkedWenful := by
  obtain ⟨w, hw, hwen, x, hx, hne⟩ := h
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
    by_cases e' : t = s
    · subst e'
      rcases exists_wenful_of_mem_splitWord hp hwen hx with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨p.1, h1, a, x, b, hne⟩
      · exact ⟨p.2, h2, a, x, b, hne⟩
    · exact ⟨_, hs t ht e', hwen, x, hx, hne⟩
  · exact ⟨w, hl w hw, hwen, x, hx, hne⟩

end Diagram

namespace ArrowOp

/-- The unzip of the edge that starts at a stem keeps a wen and an arrow end on one word. -/
theorem markedWenful_of_mem_unzipFrom (v : ℕ) {d : Diagram Unit} (h : d.MarkedWenful) :
    ∀ t ∈ unzipFrom v d, t.2.MarkedWenful := by
  have hself : ∀ t ∈ [((1 : ℤ), d)], t.2.MarkedWenful := fun t ht => by
    rw [List.mem_singleton.1 ht]
    exact h
  have hW : ∀ L : List Strand, (d.setStrands L).words = L.map (fun t => t.2.1) ++ d.loops :=
    fun _ => rfl
  have hW' : ∀ (n : ℕ) (L : List Strand),
      (Diagram.mk d.ends d.vertices n L d.loops d.chords).words =
        L.map (fun t => t.2.1) ++ d.loops := fun _ _ => rfl
  unfold unzipFrom
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact hself
  | some s =>
    simp only
    split
    · next v' l =>
      split_ifs
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        simp only [edgeUnzipWith, hs]
        refine ((MarkedWenful.fuse (MarkedWenful.fuse (MarkedWenful.fuse
          (MarkedWenful.fuse (h.of_splitWord hp (fun t ht e => ?_) (fun w hw => ?_) ?_ ?_) _) _)
          _) _).mapEnds _).setVertices _
        all_goals rw [hW]
        · exact List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).2 ht)), rfl⟩)
        · exact List.mem_append_right _ hw
        · exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
        · exact List.mem_append_left _
            (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      · exact hself
    · next c =>
      split_ifs
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        simp only [discUnzipWith, hs]
        refine ((MarkedWenful.fuse (MarkedWenful.fuse
          (h.of_splitWord hp (fun t ht e => ?_) (fun w hw => ?_) ?_ ?_) _) _).mapEnds
          _).setVertices _
        all_goals rw [hW']
        · exact List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).2 ht)), rfl⟩)
        · exact List.mem_append_right _ hw
        · exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
        · exact List.mem_append_left _
            (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      · exact hself
    · exact hself

/-- Every term of an auxiliary operation on a diagram with a wen and an arrow end on one word
has such a word. -/
theorem markedWenful_of_mem_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit}
    (h : d.MarkedWenful) : ∀ t ∈ aux i d, t.2.MarkedWenful := by
  have hself : ∀ t ∈ [((1 : ℤ), d)], t.2.MarkedWenful := fun t ht => by
    rw [List.mem_singleton.1 ht]
    exact h
  rcases i with (ε | ε | ε) | u
  · change ∀ t ∈ switch ε d, t.2.MarkedWenful
    unfold switch
    cases d.strandAt ε with
    | none => exact hself
    | some s => exact fun t ht => by rw [List.mem_singleton.1 ht]; exact h.switch id ε
  · change ∀ t ∈ unzip ε d, t.2.MarkedWenful
    unfold unzip
    split
    · split_ifs
      · split
        · exact markedWenful_of_mem_unzipFrom _ h
        · split_ifs
          · exact markedWenful_of_mem_unzipFrom _ h
          · exact hself
        · split_ifs
          · intro t ht
            obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
            exact ((markedWenful_of_mem_unzipFrom _ (((h.switch id _).switch id _).switch id _)
              t' ht').switch id _).switch id _
          · exact hself
        · exact hself
      · exact hself
    · exact hself
  · change ∀ t ∈ delete ε d, t.2.MarkedWenful
    unfold delete
    split
    · next i w j hs =>
      split_ifs with hl
      · intro t ht
        rw [List.mem_singleton.1 ht]
        refine h.delete ε fun s hs' x hx => ?_
        rw [hs] at hs'
        cases hs'
        exact (List.count_eq_length.1 hl.symm x hx).symm
      · exact fun t ht => absurd ht List.not_mem_nil
    · exact hself
  · intro t ht
    rw [List.mem_singleton.1 (show t ∈ wenjugate d from ht)]
    exact h

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The combinations of the classes of the valid arrow diagrams with a wen and an arrow end on
one word. -/
noncomputable def wenfulSpan : Submodule K (Raw K o) :=
  Submodule.span K (of K o '' {d | d.Valid ∧ d.MarkedWenful})

variable {K o}

/-- The class of a valid diagram with a wen and an arrow end on one word. -/
theorem of_mem_wenfulSpan {d : Diagram Unit} (hd : d.Valid) (hw : d.MarkedWenful) :
    of K o d ∈ wenfulSpan K o :=
  Submodule.subset_span ⟨d, ⟨hd, hw⟩, rfl⟩

/-- The disjoint union of an element of `wenfulSpan` with anything lies in it. -/
theorem juxt_mem_wenfulSpan_left {x : Raw K o} (hx : x ∈ wenfulSpan K o) (y : Raw K o) :
    juxt K o x y ∈ wenfulSpan K o := by
  unfold wenfulSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ⟨ha, hw⟩, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (ideal K o) y
    induction z using Finsupp.induction_linear with
    | zero => exact (map_zero (juxt K o (of K o a))).symm ▸ Submodule.zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact Submodule.add_mem _ hf hg
    | single b r =>
      change juxt K o (of K o a) (mk K o (Finsupp.single b r)) ∈ _
      rw [show Finsupp.single b r = r • Finsupp.single b (1 : K) by simp, map_smul, map_smul]
      refine Submodule.smul_mem _ r ?_
      by_cases hb : b.Valid
      · change juxt K o (of K o a) (of K o b) ∈ _
        rw [juxt_of K o ha hb]
        exact of_mem_wenfulSpan (ha.juxt hb) (markedWenful_juxt (Or.inl hw))
      · unfold of
        rw [juxt_mk]
        unfold juxtLin
        rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
          Finsupp.linearCombination_single, one_smul, one_smul, juxtTerms,
          if_neg fun h => hb h.2, ArrowFlow.formalSum_nil, map_zero]
        exact Submodule.zero_mem _
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x x' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h h'
  | smul r x _ h => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h

/-- The disjoint union of anything with an element of `wenfulSpan` lies in it. -/
theorem juxt_mem_wenfulSpan_right (y : Raw K o) {x : Raw K o} (hx : x ∈ wenfulSpan K o) :
    juxt K o y x ∈ wenfulSpan K o := by
  unfold wenfulSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, ⟨hb, hw⟩, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (ideal K o) y
    induction z using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hf hg
    | single a r =>
      change juxt K o (mk K o (Finsupp.single a r)) (of K o b) ∈ _
      rw [show Finsupp.single a r = r • Finsupp.single a (1 : K) by simp, map_smul, map_smul,
        LinearMap.smul_apply]
      refine Submodule.smul_mem _ r ?_
      by_cases ha : a.Valid
      · change juxt K o (of K o a) (of K o b) ∈ _
        rw [juxt_of K o ha hb]
        exact of_mem_wenfulSpan (ha.juxt hb) (markedWenful_juxt (Or.inr hw))
      · unfold of
        rw [juxt_mk]
        unfold juxtLin
        rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
          Finsupp.linearCombination_single, one_smul, one_smul, juxtTerms,
          if_neg fun h => ha h.1, ArrowFlow.formalSum_nil, map_zero]
        exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x x' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul r x _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

/-- The wiring diagrams keep `wenfulSpan`. -/
theorem rewire_mem_wenfulSpan {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {x : Raw K o} (hx : x ∈ wenfulSpan K o) :
    rewire K o W x ∈ wenfulSpan K o := by
  refine Submodule.mem_comap.1 ((Submodule.span_le
    (p := (wenfulSpan K o).comap (rewire K o W))).2 ?_ hx)
  rintro _ ⟨d, ⟨hd, hw⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, rewire_of K o W hd]
  exact of_mem_wenfulSpan (hd.rewire W) (hw.rewire W)

/-- The auxiliary operations keep `wenfulSpan`. -/
theorem aux_mem_wenfulSpan (i : (End ⊕ End ⊕ End) ⊕ Unit) {x : Raw K o}
    (hx : x ∈ wenfulSpan K o) : aux K o i x ∈ wenfulSpan K o := by
  refine Submodule.mem_comap.1 ((Submodule.span_le
    (p := (wenfulSpan K o).comap (aux K o i))).2 ?_ hx)
  rintro _ ⟨d, ⟨hd, hw⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, aux_of K o i hd]
  refine list_sum_mem fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
  exact Submodule.smul_mem _ _ (of_mem_wenfulSpan (ArrowOp.valid_of_mem_aux hd i ht)
    (ArrowOp.markedWenful_of_mem_aux i hw t ht))

/-! ### The subspace divided out is homogeneous for the skeleta -/

variable (K)

open Classical in
/-- A linear map that preserves the subspace divided out and sends the diagrams on a skeleton
to combinations on one skeleton preserves the combinations all of whose parts on skeleta lie
in that subspace. -/
theorem filter_skeleton_map_mem_ideal (f : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K))
    (F : Skeleton ORel ofoamAux → Skeleton ORel ofoamAux)
    (hN : ∀ y ∈ ideal K true, f y ∈ ideal K true)
    (hf : ∀ d : Diagram Unit,
      f (Finsupp.single d 1) ∈ skeletonSpan K ORel ofoamAux (F (Quot.mk _ d.skeleton)))
    {x : Diagram Unit →₀ K}
    (hx : ∀ c : Skeleton ORel ofoamAux,
      x.filter (fun d : Diagram Unit => Quot.mk _ d.skeleton = c) ∈ ideal K true)
    (c : Skeleton ORel ofoamAux) :
    (f x).filter (fun d : Diagram Unit => Quot.mk _ d.skeleton = c) ∈ ideal K true := by
  obtain ⟨cls, hcls⟩ : ∃ cls : Diagram Unit → Skeleton ORel ofoamAux,
      ∀ d, cls d = Quot.mk _ d.skeleton := ⟨_, fun _ => rfl⟩
  simp only [← hcls] at hf hx ⊢
  have hsum : x = ∑ c' ∈ x.support.image cls, x.filter (fun d => cls d = c') := by
    ext d
    simp only [Finsupp.finsetSum_apply, Finsupp.filter_apply, Finset.sum_ite_eq,
      Finset.mem_image, Finsupp.mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h ⟨d, h', rfl⟩
  rw [hsum, map_sum, Finsupp.filter_sum]
  refine Submodule.sum_mem _ fun c' _ => ?_
  have hmem : f (x.filter fun d => cls d = c') ∈ skeletonSpan K ORel ofoamAux (F c') := by
    rw [← Finsupp.sum_single (x.filter fun d => cls d = c'), map_finsuppSum]
    refine Submodule.sum_mem _ fun d hd => ?_
    simp only [Finsupp.support_filter, Finset.mem_filter] at hd
    dsimp only
    rw [show ∀ r : K, Finsupp.single d r = r • Finsupp.single d (1 : K) by simp, map_smul, ← hd.2]
    exact Submodule.smul_mem _ _ (hf d)
  by_cases e : F c' = c
  · rw [(Finsupp.filter_eq_self_iff _ _).2 fun d hd => by
      rw [hcls, ← e]
      exact (mem_skeletonSpan.1 hmem d (Finsupp.mem_support_iff.2 hd)).2]
    exact hN _ (hx c')
  · rw [(Finsupp.filter_eq_zero_iff _ _).2 fun d hd => by
      by_contra h'
      exact e ((mem_skeletonSpan.1 hmem d (Finsupp.mem_support_iff.2 h')).2.symm.trans
        ((hcls d).symm.trans hd))]
    exact Submodule.zero_mem _

open Classical in
/-- The relations of arrow diagrams on orientable skeleta lie on one skeleton each. -/
theorem filter_skeleton_rel_mem_ideal {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K true)
    (c : Skeleton ORel ofoamAux) :
    r.filter (fun d : Diagram Unit => Quot.mk _ d.skeleton = c) ∈ ideal K true := by
  suffices ∃ c₀ : Skeleton ORel ofoamAux, ∀ d ∈ r.support, Quot.mk _ d.skeleton = c₀ by
    obtain ⟨c₀, h⟩ := this
    by_cases e : c₀ = c
    · rw [(Finsupp.filter_eq_self_iff _ _).2 fun d hd =>
        (h d (Finsupp.mem_support_iff.2 hd)).trans e]
      exact subset_ideal K true hr
    · rw [(Finsupp.filter_eq_zero_iff _ _).2 fun d hd => by
        by_contra h'
        exact e ((h d (Finsupp.mem_support_iff.2 h')).symm.trans hd)]
      exact Submodule.zero_mem _
  have hbind : ∀ (d : Diagram Unit) (f : Mark → List Mark),
      (∀ z, wenCount (f z) = if z = Mark.wen then 1 else 0) →
        ((d.bindMarks f).skeleton : Diagram Bool) = d.skeleton :=
    fun d f hf => skeleton_mapWords d (WFoamB.wenCount_flatMap f hf)
  have hre : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool), m ≠ Mark.wen → m' ≠ Mark.wen →
      ((ArrowRel.reattach d m m' b).skeleton : Diagram Bool) = d.skeleton := by
    intro d m m' b hm hm'
    refine hbind d _ fun z => ?_
    by_cases hz : z = Mark.wen
    · subst hz
      simp [Ne.symm hm, Ne.symm hm', wenCount]
    · simp only [hz, if_false]
      split_ifs <;>
        simp [wenCount, hz, hm, hm']
  have hkey : ∀ (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      (∀ t ∈ ts, (t.2.skeleton : Diagram Bool) = d.skeleton) →
        ∃ c₀ : Skeleton ORel ofoamAux,
          ∀ e ∈ (ArrowRel.formalSum K ts).support, Quot.mk _ e.skeleton = c₀ := by
    intro d ts h
    exact ⟨Quot.mk _ d.skeleton, fun e he => by
      obtain ⟨t, ht, rfl⟩ := (Finsupp.mem_supported K _).1
        (formalSum_mem_supported K (S := {e | ∃ t ∈ ts, e = t.2}) fun t ht => ⟨t, ht, rfl⟩) he
      rw [h t ht]⟩
  rcases hr with (((((⟨d, d', hd, hd', hs, rfl⟩ | ⟨d, a, b, -, -, -, -, rfl | rfl⟩) |
    ⟨-, d, a, -, -, rfl⟩) | ⟨d, v, m, -, -, -, hm, rfl⟩) | ⟨d, k, a, -, -, -, rfl⟩) |
    ⟨ho, -⟩) | ⟨ho, -⟩
  · refine ⟨Quot.mk _ d.skeleton, fun e he => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub he) with he | he <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]
    rcases hs with hs | ⟨g, rfl⟩
    · exact (Quot.sound (Cong.of _ _
        (Or.inl ⟨hd.skeleton, hd'.skeleton, Or.inl hs.skeleton⟩))).symm
    · rw [skeleton_mapMarks d (Mark.map_eq_wen g)]
  · refine hkey d _ fun t ht => ?_
    simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hre d _ _ _ (over_ne_wen a) (over_ne_wen b)
  · refine hkey d _ fun t ht => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hre d _ _ _ (under_ne_wen a) (over_ne_wen b)
    · exact hre d _ _ _ (under_ne_wen a) (over_ne_wen b)
    · exact hre d _ _ _ (under_ne_wen a) (under_ne_wen b)
    · exact hre d _ _ _ (under_ne_wen a) (under_ne_wen b)
  · refine hkey d _ fun t ht => ?_
    simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hre d _ _ _ (under_ne_wen a) (over_ne_wen a)
  · refine hkey d _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    rw [skeleton_insertAt _ _ hm]
    refine hbind d _ fun z => ?_
    by_cases hz : z = m
    · subst hz
      simp [wenCount, hm]
    · by_cases hzw : z = Mark.wen
      · subst hzw
        simp [wenCount, hz]
      · simp [wenCount, hz, hzw]
  · refine ⟨Quot.mk _ d.skeleton, fun e he => ?_⟩
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]
    unfold ArrowRel.cpTerm
    rw [skeleton_insertAt _ _ (under_ne_wen a), hbind d _ fun z => ?_]
    by_cases hz : z = Mark.under a
    · subst hz
      simp [wenCount, under_ne_wen a]
    · by_cases hzw : z = Mark.wen
      · subst hzw
        simp [wenCount, hz]
      · simp [wenCount, hz, hzw]
  · cases ho
  · cases ho

open Classical in
/-- **The subspace divided out is homogeneous for the skeleta of orientable foams**: with a
combination it contains its part on every skeleton. -/
theorem filter_skeleton_mem_ideal {x : Diagram Unit →₀ K} (hx : x ∈ ideal K true)
    (c : Skeleton ORel ofoamAux) :
    x.filter (fun d : Diagram Unit => Quot.mk _ d.skeleton = c) ∈ ideal K true := by
  let N : Submodule K (Diagram Unit →₀ K) :=
    { carrier := {y | ∀ c : Skeleton ORel ofoamAux,
        y.filter (fun d : Diagram Unit => Quot.mk _ d.skeleton = c) ∈ ideal K true}
      zero_mem' := fun c => by rw [Finsupp.filter_zero]; exact Submodule.zero_mem _
      add_mem' := fun ha hb c => by rw [Finsupp.filter_add]; exact add_mem (ha c) (hb c)
      smul_mem' := fun r y hy c => by rw [Finsupp.filter_smul]; exact Submodule.smul_mem _ r (hy c) }
  suffices hN : ideal K true ≤ N from hN hx c
  refine sInf_le ⟨fun r hr => filter_skeleton_rel_mem_ideal K hr, ?_, ?_, ?_, ?_⟩
  · intro a y hy
    refine filter_skeleton_map_mem_ideal K (juxtLin K (Finsupp.single a 1))
      (Skeleton.juxt (Quot.mk _ a.skeleton)) (fun y hy => ideal_juxt_right K true _ hy)
      (fun d => ?_) hy
    by_cases h : a.Valid ∧ d.Valid
    · exact juxtLin_mem_skeletonSpan (single_mem_skeletonSpan h.1 rfl 1)
        (single_mem_skeletonSpan h.2 rfl 1)
    · unfold juxtLin
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
        Finsupp.linearCombination_single, one_smul, one_smul, juxtTerms, if_neg h,
          ArrowFlow.formalSum_nil]
      exact Submodule.zero_mem _
  · intro a y hy
    refine filter_skeleton_map_mem_ideal K ((juxtLin K).flip (Finsupp.single a 1))
      (fun c => Skeleton.juxt c (Quot.mk _ a.skeleton))
      (fun y hy => ideal_juxt_left K true _ hy) (fun d => ?_) hy
    rw [LinearMap.flip_apply]
    by_cases h : d.Valid ∧ a.Valid
    · exact juxtLin_mem_skeletonSpan (single_mem_skeletonSpan h.1 rfl 1)
        (single_mem_skeletonSpan h.2 rfl 1)
    · unfold juxtLin
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
        Finsupp.linearCombination_single, one_smul, one_smul, juxtTerms, if_neg h,
          ArrowFlow.formalSum_nil]
      exact Submodule.zero_mem _
  · intro ins out W y hy
    refine filter_skeleton_map_mem_ideal K (rewireLin K W) (Skeleton.rewire W)
      (fun y hy => ideal_rewire K true W hy) (fun d => ?_) hy
    by_cases hd : d.Valid
    · exact rewireLin_mem_skeletonSpan W (single_mem_skeletonSpan hd rfl 1)
    · unfold rewireLin guard
      rw [Finsupp.linearCombination_single, if_neg hd, ArrowFlow.formalSum_nil, smul_zero]
      exact Submodule.zero_mem _
  · intro i y hy
    refine filter_skeleton_map_mem_ideal K (auxLin K i) (Skeleton.aux i)
      (fun y hy => ideal_aux K true i hy) (fun d => ?_) hy
    by_cases hd : d.Valid
    · exact auxLin_mem_skeletonSpan i i (fun _ => rfl) (single_mem_skeletonSpan hd rfl 1)
    · rw [auxLin_single_of_not_valid K i hd]
      exact Submodule.zero_mem _

/-- **The arrow diagrams on a skeleton of orientable foams meet `wenfulSpan` only in zero.** -/
theorem eq_zero_of_mem_part_of_mem_wenfulSpan (s : oSkeletonSig.Kind) (m : ℕ) {x : Raw K true}
    (hx : x ∈ part K true s m) (hw : x ∈ wenfulSpan K true) : x = 0 := by
  classical
  obtain ⟨y, hy, hys⟩ := exists_wenFree_of_mem_part_true K s m hx
  have he : wenfulSpan K true = (Finsupp.supported K K
      {d : Diagram Unit | d.Valid ∧ d.MarkedWenful}).map (mk K true) := by
    unfold wenfulSpan
    rw [Finsupp.supported_eq_span_single, Submodule.map_span, Set.image_image]
    rfl
  rw [he] at hw
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hw
  have hz' : z.filter (fun d : Diagram Unit =>
      (Quot.mk _ d.skeleton : Skeleton ORel ofoamAux) = s.1) = 0 ∨ y = 0 := by
    by_cases h0 : y = 0
    · exact Or.inr h0
    obtain ⟨e, he'⟩ := Finsupp.support_nonempty_iff.2 h0
    obtain ⟨hev, -, hef, hes⟩ := hys e he'
    refine Or.inl ((Finsupp.filter_eq_zero_iff _ _).2 fun d hd => ?_)
    by_contra h'
    obtain ⟨hdv, w, hwd, hwen, -⟩ := (Finsupp.mem_supported K z).1 hz
      (Finsupp.mem_support_iff.2 h')
    have hsame := Skeleton.same_skeleton_of_mk_eq_orientable hev.skeleton hdv.skeleton
      (hes.trans hd.symm)
    have hmarks : ∀ {σ τ : Type} (a : Diagram σ),
        Mark.wen ∈ (a.skeleton : Diagram τ).marks ↔ Mark.wen ∈ a.marks := fun {σ τ} a => by
      have hs : (a.skeleton : Diagram τ).marks =
          a.marks.filter fun x => decide (x = Mark.wen) := by
        simp [Diagram.skeleton, marks, words, List.filter_append, List.filter_flatten,
          Function.comp_def]
      simp [hs]
    have hm := hsame.mem_marks_iff Mark.wen
    rw [hmarks, hmarks, hmarks, hmarks] at hm
    exact hef (hm.1 (mem_marks_of_mem_words hwd hwen))
  rcases hz' with hz' | h0
  · have hd0 : y - z ∈ ideal K true :=
      (Submodule.Quotient.eq _).1 (hy.trans hzx.symm)
    have hf := filter_skeleton_mem_ideal K hd0 s.1
    rw [Finsupp.filter_sub, hz', sub_zero, (Finsupp.filter_eq_self_iff _ _).2 fun d hd =>
      (hys d (Finsupp.mem_support_iff.2 hd)).2.2.2] at hf
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).2 hf
  · rw [← hy, h0, map_zero]

end ArrowSpace

end WFoamB
