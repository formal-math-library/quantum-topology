import Canon.WFoam.SignedKTG
import Canon.Lemmas.WFoam.ArrowRestrict
import Canon.Lemmas.WFoam.ArrowCoproductOps
import Canon.Lemmas.WFoam.WenParityOps

/-!
# Forgetting the crossings of diagrams of knotted trivalent graphs

The operations of signed knotted trivalent graphs, on Gauss diagrams, commute with the
forgetting of the crossings (`WFoamB.SKTG.skeleton_gaussUnary`, `WFoamB.SKTG.skeleton_glue`),
keep the chords (`WFoamB.SKTG.hasChords_gaussUnary`, `WFoamB.SKTG.hasChords_glue`), and, on
valid graphs, do not depend on the order in which the edges are listed or on where the closed
components start (`WFoamB.SKTG.relisted_graphUnary`, `WFoamB.SKTG.relisted_glue`). Reidemeister
moves keep the skeleton (`WFoamB.SKTG.relisted_skeleton_of_move`).
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {σ : Type}

/-- The words of a skeleton: the wens of a word. -/
abbrev wens (w : List Mark) : List Mark :=
  w.filter fun x => decide (x = Mark.wen)

/-- A skeleton is the diagram with its words reduced to their wens and without chords. -/
theorem skeleton_reword (d : Diagram σ) :
    (d.skeleton : Diagram Unit) = d.reword wens [] :=
  rfl

theorem wens_append (u v : List Mark) : wens (u ++ v) = wens u ++ wens v :=
  List.filter_append u v

/-- Renumbering the crossings keeps the wens. -/
theorem wens_map (τ : ℕ → ℕ) (w : List Mark) : wens (w.map (Mark.map τ)) = wens w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rcases m with (c | c) | u
    · exact ih
    · exact ih
    · exact congrArg (List.cons Mark.wen) ih

/-- Shifting the numbers of the chords does nothing to a word of wens. -/
theorem map_wens (τ : ℕ → ℕ) (w : List Mark) : (wens w).map (Mark.map τ) = wens w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rcases m with (c | c) | u
    · exact ih
    · exact ih
    · exact congrArg (List.cons Mark.wen) ih

/-- The copies of the passages on a doubled edge have the wens of the word. -/
theorem wens_flatMap_doubleMark (signs : List Bool) (t : Bool) (w : List Mark) (far : Bool)
    (x : List Mark) : wens (x.flatMap (doubleMark signs t w far)) = wens x := by
  induction x with
  | nil => rfl
  | cons m x ih =>
    rw [List.flatMap_cons, wens_append, ih]
    rcases m with (c | c) | u
    · have h : wens (doubleMark signs t w far (Mark.over c)) = [] := by
        simp only [doubleMark, Mark.over]
        split_ifs <;> rfl
      show wens (doubleMark signs t w far (Mark.over c)) ++ _ = _
      rw [h]
      rfl
    · have h : wens (doubleMark signs t w far (Mark.under c)) = [] := by
        simp only [doubleMark, Mark.under]
        split_ifs <;> rfl
      show wens (doubleMark signs t w far (Mark.under c)) ++ _ = _
      rw [h]
      rfl
    · rfl

/-! ### Commutation with the forgetting of the crossings -/

theorem skeleton_switchWith {flip : σ → σ} {d : Diagram σ} (hd : d.HasSkeleton) (ε : End) :
    ((switchWith flip ε d).skeleton : Diagram Unit) = switchWith id ε (d.skeleton) := by
  cases hs : d.strandAt ε with
  | none =>
    have hs' : (d.skeleton : Diagram Unit).strandAt ε = none := by
      rw [skeleton_reword, strandAt_reword, hs]
      rfl
    unfold switchWith
    rw [hs, hs']
  | some s =>
    have hs' : (d.skeleton : Diagram Unit).strandAt ε = some (s.1, wens s.2.1, s.2.2) := by
      rw [skeleton_reword, strandAt_reword, hs]
      rfl
    have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
    unfold switchWith
    rw [hs, hs']
    simp only [Diagram.switch]
    rw [hs, hs']
    simp only [Diagram.skeleton, setVertices, setStrands, setChords, strands_mk, loops_mk,
      ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map, List.zipIdx_nil, List.map_nil]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl, if_pos rfl]
      simp only [wens, List.filter_reverse]
    · have hne : ((t.1, wens t.2.1, t.2.2) : Strand) ≠ (s.1, wens s.2.1, s.2.2) := fun e =>
        hts (hd.eq_of_start ht hsm (Prod.mk.inj e).1)
      rw [if_neg hne, if_neg hts]

theorem skeleton_switchLoop {flip : σ → σ} (k : ℕ) (d : Diagram σ) :
    ((switchLoop flip k d).skeleton : Diagram Unit) = switchLoop id k (d.skeleton) := by
  unfold switchLoop
  rw [show (d.skeleton : Diagram Unit).loops = d.loops.map wens from rfl, List.getElem?_map]
  cases d.loops[k]? with
  | none => rfl
  | some w =>
    simp only [Option.map_some, Diagram.skeleton, setLoops, setChords, strands_mk, loops_mk,
      ends_mk, vertices_mk, caps_mk, chords_mk, List.zipIdx_nil, List.map_nil, List.map_set,
      wens, List.filter_reverse]

/-- Forgetting the crossings of a renumbered diagram. -/
theorem skeleton_compact (d : Diagram σ) :
    ((compact d).skeleton : Diagram Unit) = d.skeleton := by
  simp only [compact, Diagram.skeleton, mapMarks, setStrands, setLoops, setChords, strands_mk,
    loops_mk, ends_mk, vertices_mk, caps_mk, List.map_map, Function.comp_def]
  congr 1
  · exact List.map_congr_left fun s _ =>
      congrArg (fun z => ((s.1, z, s.2.2) : Strand)) (wens_map _ _)
  · exact List.map_congr_left fun w _ => wens_map _ w

/-- Unzipping with given words commutes with forgetting the crossings. -/
theorem skeleton_unzipWith (v v' : ℕ) (a b : List Mark) (d : Diagram σ) :
    ((unzipWith v v' a b d).skeleton : Diagram Unit) =
      unzipWith v v' (wens a) (wens b) (d.skeleton) := by
  simp only [skeleton_reword]
  unfold unzipWith
  rw [strandFrom_reword]
  cases hs : d.strandFrom (End.leg v 0) with
  | none => rfl
  | some s =>
    simp only [Option.map_some]
    have he : (d.reword wens ([] : List Unit)).setStrands
        ((End.leg v 1, wens a, End.leg v' 2) :: (End.leg v 2, wens b, End.leg v' 1) ::
          (d.reword wens ([] : List Unit)).strands.erase (s.1, wens s.2.1, s.2.2)) =
        (d.setStrands ((End.leg v 1, a, End.leg v' 2) :: (End.leg v 2, b, End.leg v' 1) ::
          d.strands.erase s)).reword wens [] := by
      simp only [reword, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
        chords_mk, List.map_cons]
      rw [map_erase_of_find? (fun t : Strand => (t.1, wens t.2.1, t.2.2))
        (fun t : Strand => decide (t.1 = End.leg v 0)) d.strands s hs]
    rw [he, fuse_reword wens _ wens_append, fuse_reword wens _ wens_append,
      fuse_reword wens _ wens_append, fuse_reword wens _ wens_append, mapEnds_reword,
      vertices_reword, setVertices_reword]

/-- Whether an edge can be unzipped does not depend on the words. -/
theorem unzippable_skeleton (v v' : ℕ) (d : Diagram σ) :
    Unzippable v v' (d.skeleton : Diagram Unit) ↔ Unzippable v v' d := by
  simp only [Unzippable, skeleton_reword, isOut_reword, strandFrom_reword, vertices_reword,
    Option.isSome_map]

theorem skeleton_unzipFrom (v : ℕ) (d : Diagram Bool) :
    ((unzipFrom v d).skeleton : Diagram Unit) = graphUnzipFrom v (d.skeleton) := by
  unfold unzipFrom graphUnzipFrom
  rw [show (d.skeleton : Diagram Unit).strandFrom (End.leg v 0) =
    (d.strandFrom (End.leg v 0)).map (fun s => (s.1, wens s.2.1, s.2.2)) from
      strandFrom_reword _ _ d _]
  rcases hs : d.strandFrom (End.leg v 0) with _ | ⟨a, w, i | ⟨v', l⟩ | c⟩
  · rfl
  · rfl
  · simp only [Option.map_some]
    by_cases h : l = 0 ∧ Unzippable v v' d
    · rw [if_pos h, if_pos (show l = 0 ∧ Unzippable v v' (d.skeleton : Diagram Unit) from
        ⟨h.1, (unzippable_skeleton v v' d).2 h.2⟩), skeleton_compact, skeleton_unzipWith]
      have hd : ((doubleEdge v w d).1.skeleton : Diagram Unit) = d.skeleton := by
        simp only [doubleEdge, Diagram.skeleton, bindMarks, setStrands, setLoops, setChords,
          strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_map, Function.comp_def]
        congr 1
        · exact List.map_congr_left fun s _ =>
            congrArg (fun z => ((s.1, z, s.2.2) : Strand)) (wens_flatMap_doubleMark _ _ _ _ _)
        · exact List.map_congr_left fun u _ => wens_flatMap_doubleMark _ _ _ _ u
      rw [hd]
      have hn : wens (doubleEdge v w d).2.1 = wens w := wens_flatMap_doubleMark _ _ _ _ _
      have hf : wens (doubleEdge v w d).2.2 = wens w := wens_flatMap_doubleMark _ _ _ _ _
      split_ifs <;> simp only [hn, hf]
    · rw [if_neg h, if_neg fun g => h ⟨g.1, (unzippable_skeleton v v' d).1 g.2⟩]
  · rfl

theorem skeleton_unzip (ε : End) (d : Diagram Bool) :
    ((SKTG.unzip ε d).skeleton : Diagram Unit) = graphUnzip ε (d.skeleton) := by
  rcases ε with i | ⟨v, l⟩ | c
  · rfl
  · simp only [SKTG.unzip, graphUnzip]
    by_cases hl : l = 0
    · rw [if_pos hl, if_pos hl, skeleton_reword d, strandFrom_reword, strandInto_reword]
      rcases hf : d.strandFrom (End.leg v 0) with _ | s
      · rcases hi : d.strandInto (End.leg v 0) with _ | ⟨j | ⟨v', l'⟩ | c, w, e⟩
        · rfl
        · rfl
        · simp only [Option.map_none, Option.map_some]
          split_ifs
          · rw [skeleton_unzipFrom, skeleton_reword]
          · rw [skeleton_reword]
        · rfl
      · simp only [Option.map_some]
        rw [skeleton_unzipFrom, skeleton_reword]
    · rw [if_neg hl, if_neg hl]
  · rfl

/-- The operations with one input commute with the forgetting of the crossings. -/
theorem skeleton_gaussUnary (i : Op₁) {d : Diagram Bool} (hd : d.HasSkeleton) :
    ((gaussUnary i d).skeleton : Diagram Unit) = graphUnary i (d.skeleton) := by
  rcases i with (ε | k) | ε
  · exact skeleton_switchWith hd ε
  · exact skeleton_switchLoop k d
  · exact skeleton_unzip ε d

/-- Disjoint union commutes with the forgetting of the crossings. -/
theorem skeleton_juxt (T S : Diagram σ) :
    ((juxt T S).skeleton : Diagram Unit) = juxt (T.skeleton) (S.skeleton) := by
  simp only [juxt, Diagram.skeleton, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    chords_mk, List.map_append, List.map_map, Function.comp_def, List.length_nil, List.append_nil]
  congr 1
  · refine congrArg _ (List.map_congr_left fun s _ => ?_)
    exact congrArg (fun z => ((_, z, _) : Strand)) ((wens_map _ _).trans (map_wens _ _).symm)
  · refine congrArg _ (List.map_congr_left fun w _ => ?_)
    exact (wens_map _ w).trans (map_wens _ w).symm

/-- The edge found at an end of the first diagram is found first in a juxtaposition. -/
theorem find?_juxt {T S : Diagram σ} {ε : End} {s : Strand} (hs : T.strandAt ε = some s) :
    (juxt T S).strands.find? (fun t => decide (t.1 = ε ∨ t.2.2 = ε)) = some s := by
  simp only [juxt, strands_mk, List.find?_append]
  rw [show T.strands.find? _ = some s from hs]
  rfl

theorem insertable_skeleton (S : Diagram σ) :
    Insertable (S.skeleton : Diagram Unit) ↔ Insertable S := by
  simp only [Insertable, skeleton_reword, isOut_reword, ends_reword]

theorem skeleton_insert (ε : End) (T S : Diagram σ) :
    ((SKTG.insert ε T S).skeleton : Diagram Unit) = SKTG.insert ε (T.skeleton) (S.skeleton) := by
  unfold SKTG.insert
  rw [show (T.skeleton : Diagram Unit).strandAt ε =
    (T.strandAt ε).map (fun s => (s.1, wens s.2.1, s.2.2)) from strandAt_reword _ _ T _]
  cases hs : T.strandAt ε with
  | none => rfl
  | some s =>
    simp only [Option.map_some]
    by_cases hS : Insertable S
    · rw [if_pos hS, if_pos ((insertable_skeleton S).2 hS), ← skeleton_juxt,
        show (S.skeleton : Diagram Unit).isOut (End.tangle 0) = S.isOut (End.tangle 0) from
          isOut_reword _ _ S _]
      simp only [skeleton_reword, strands_reword, ends_reword]
      generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i
      have he : ((juxt T S).reword wens ([] : List Unit)).setStrands
          ((s.1, [], End.tangle (T.ends + i)) :: (End.tangle (T.ends + (1 - i)), wens s.2.1,
            s.2.2) :: ((juxt T S).strands.map fun t => (t.1, wens t.2.1, t.2.2)).erase
              (s.1, wens s.2.1, s.2.2)) =
          ((juxt T S).setStrands ((s.1, [], End.tangle (T.ends + i)) ::
            (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) ::
              (juxt T S).strands.erase s)).reword wens [] := by
        simp only [reword, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
          chords_mk, List.map_cons]
        rw [map_erase_of_find? (fun t : Strand => (t.1, wens t.2.1, t.2.2))
          (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) (juxt T S).strands s (find?_juxt hs)]
        rfl
      rw [he, fuse_reword wens _ wens_append, fuse_reword wens _ wens_append, setEnds_reword]
    · rw [if_neg hS, if_neg fun h => hS ((insertable_skeleton S).1 h)]

theorem skeleton_insertLoop (k : ℕ) (T S : Diagram σ) :
    ((insertLoop k T S).skeleton : Diagram Unit) = insertLoop k (T.skeleton) (S.skeleton) := by
  unfold insertLoop
  rw [show (T.skeleton : Diagram Unit).loops = T.loops.map wens from rfl, List.getElem?_map]
  cases hs : T.loops[k]? with
  | none => rfl
  | some w =>
    simp only [Option.map_some]
    by_cases hS : Insertable S
    · rw [if_pos hS, if_pos ((insertable_skeleton S).2 hS), ← skeleton_juxt,
        show (S.skeleton : Diagram Unit).isOut (End.tangle 0) = S.isOut (End.tangle 0) from
          isOut_reword _ _ S _]
      simp only [skeleton_reword, strands_reword, loops_reword, ends_reword]
      generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i
      have he : (((juxt T S).reword wens ([] : List Unit)).setStrands
          ((End.tangle (T.ends + (1 - i)), wens w, End.tangle (T.ends + i)) ::
            (juxt T S).strands.map fun t => (t.1, wens t.2.1, t.2.2))).setLoops
              (((juxt T S).loops.map wens).eraseIdx k) =
          (((juxt T S).setStrands ((End.tangle (T.ends + (1 - i)), w, End.tangle (T.ends + i)) ::
            (juxt T S).strands)).setLoops ((juxt T S).loops.eraseIdx k)).reword wens [] := by
        simp only [reword, setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk,
          caps_mk, chords_mk, List.map_cons, List.eraseIdx_map]
      rw [he, fuse_reword wens _ wens_append, fuse_reword wens _ wens_append, setEnds_reword]
    · rw [if_neg hS, if_neg fun h => hS ((insertable_skeleton S).1 h)]

/-- A valid diagram has no tangle end with the number of its tangle ends. -/
theorem ne_tangle_ends {T : Diagram σ} (hT : T.HasSkeleton) {t : Strand} (ht : t ∈ T.strands) :
    t.1 ≠ End.tangle T.ends ∧ t.2.2 ≠ End.tangle T.ends := by
  have h : ∀ e ∈ T.strandEnds, e ≠ End.tangle T.ends := fun e he h => by
    have h' := hT.subset (h ▸ he)
    simp only [skeletonEnds, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with (⟨i, hi, e⟩ | ⟨v, -, e | e | e⟩) | ⟨c, -, e⟩
    · exact hi.ne (Sum.inl.inj e)
    · exact Sum.inl_ne_inr e
    · exact Sum.inl_ne_inr e
    · exact Sum.inl_ne_inr e
    · exact Sum.inr_ne_inl e
  exact ⟨h _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩), h _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)⟩

theorem skeleton_stick (ε : End) (sg : Bool) {T : Diagram σ} (hT : T.HasSkeleton)
    (S : Diagram σ) :
    ((stick ε sg T S).skeleton : Diagram Unit) = stick ε sg (T.skeleton) (S.skeleton) := by
  unfold stick
  rw [show (T.skeleton : Diagram Unit).strandAt ε =
    (T.strandAt ε).map (fun s => (s.1, wens s.2.1, s.2.2)) from strandAt_reword _ _ T _]
  cases hs : T.strandAt ε with
  | none => rfl
  | some s =>
    simp only [Option.map_some]
    by_cases hS : S.ends = 1
    · rw [if_pos hS, if_pos (show (S.skeleton : Diagram Unit).ends = 1 from hS), ← skeleton_juxt]
      simp only [skeleton_reword, mapEnds_reword, strands_reword, ends_reword, vertices_reword,
        caps_reword, loops_reword]
      simp only [reword, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
        List.map_cons]
      have hf : ∀ f : End → End, (∀ e, e ≠ End.tangle T.ends → f e = e) →
          (((juxt T S).mapEnds f).strands).find?
            (fun t => decide (t.1 = ε ∨ t.2.2 = ε)) = some s := by
        intro f hf
        simp only [juxt, mapEnds, setStrands, strands_mk, List.map_append, List.find?_append]
        rw [show T.strands.map (fun t : Strand => (f t.1, t.2.1, f t.2.2)) = T.strands from
          (List.map_congr_left fun t ht => by
            rw [hf _ (ne_tangle_ends hT ht).1, hf _ (ne_tangle_ends hT ht).2]).trans
            (List.map_id' _), show T.strands.find? _ = some s from hs]
        rfl
      rw [map_erase_of_find? (fun t : Strand => (t.1, wens t.2.1, t.2.2))
        (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) _ s (hf _ fun e he => if_neg he)]
      rfl
    · rw [if_neg hS, if_neg (show ¬(S.skeleton : Diagram Unit).ends = 1 from hS)]

theorem skeleton_stickLoop (k : ℕ) (sg : Bool) (T S : Diagram σ) :
    ((stickLoop k sg T S).skeleton : Diagram Unit) = stickLoop k sg (T.skeleton) (S.skeleton) := by
  unfold stickLoop
  rw [show (T.skeleton : Diagram Unit).loops = T.loops.map wens from rfl, List.getElem?_map]
  cases hs : T.loops[k]? with
  | none => rfl
  | some w =>
    simp only [Option.map_some]
    by_cases hS : S.ends = 1
    · rw [if_pos hS, if_pos (show (S.skeleton : Diagram Unit).ends = 1 from hS), ← skeleton_juxt]
      simp only [skeleton_reword, mapEnds_reword, strands_reword, ends_reword, vertices_reword,
        caps_reword, loops_reword]
      simp only [reword, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
        List.map_cons, List.eraseIdx_map]
      rfl
    · rw [if_neg hS, if_neg (show ¬(S.skeleton : Diagram Unit).ends = 1 from hS)]

/-- The operations with two inputs commute with the forgetting of the crossings. -/
theorem skeleton_glue (j : Op₂) {T : Diagram σ} (hT : T.HasSkeleton) (S : Diagram σ) :
    ((glue j T S).skeleton : Diagram Unit) = glue j (T.skeleton) (S.skeleton) := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · exact skeleton_insert ε T S
  · exact skeleton_insertLoop k T S
  · show ((union T S).skeleton : Diagram Unit) = union (T.skeleton) (S.skeleton)
    unfold union
    by_cases h : T.ends = 1 ∧ S.ends = 1
    · rw [if_pos h, if_pos (show (T.skeleton : Diagram Unit).ends = 1 ∧
        (S.skeleton : Diagram Unit).ends = 1 from h), skeleton_juxt]
    · rw [if_neg h, if_neg (show ¬((T.skeleton : Diagram Unit).ends = 1 ∧
        (S.skeleton : Diagram Unit).ends = 1) from h)]
  · exact skeleton_stick ε sg hT S
  · exact skeleton_stickLoop k sg T S

end SKTG

end WFoamB
