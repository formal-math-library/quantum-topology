import Canon.Lemmas.WFoam.SKTG.Graph

/-!
# The chords and the moves of diagrams of knotted trivalent graphs

The operations on valid Gauss diagrams keep the chords
(`WFoamB.SKTG.hasChords_gaussUnary`, `WFoamB.SKTG.hasChords_glue`), so the validity of their
values is decided by the skeleta, and Reidemeister moves keep the skeleton
(`WFoamB.SKTG.relisted_skeleton_of_move`).
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {σ : Type}

/-- Reversing a closed component keeps the marks up to their order. -/
theorem hasChords_switchLoop {flip : σ → σ} (k : ℕ) {d : Diagram σ} (hd : d.HasChords) :
    (switchLoop flip k d).HasChords := by
  unfold switchLoop
  cases hs : d.loops[k]? with
  | none => exact hd
  | some w =>
    obtain ⟨hk, hkw⟩ := List.getElem?_eq_some_iff.1 hs
    refine (hasChords_congr ?_ (by simp)).2 hd
    unfold Diagram.marks Diagram.words
    simp only [setLoops, setChords, strands_mk, loops_mk, List.flatten_append]
    refine List.Perm.append_left _ (List.Perm.flatten_congr (List.forall₂_iff_get.2
      ⟨List.length_set, fun i hi hi' => ?_⟩))
    by_cases e : i = k
    · subst e
      simp [hkw]
    · simp [Ne.symm e]

/-- The copies of a passage on a doubled edge are those of the w-tangled foams, up to their
order. -/
theorem doubleMark_perm (signs : List Bool) (t : Bool) (w : List Mark) (far : Bool) (m : Mark) :
    (doubleMark signs t w far m).Perm (unzipMark signs t w far m) := by
  have key : ∀ (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (x y z : Mark),
      (if p then (if q then [x, y] else [y, x]) else [z]).Perm
        (if p then (if r then [x, y] else [y, x]) else [z]) := by
    intro p q r _ _ _ x y z
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr] <;>
      exact List.Perm.swap _ _ _
  rcases m with (c | c) | u
  · exact key _ _ _ _ _ _
  · exact key _ _ _ _ _ _
  · exact List.Perm.refl _

/-- The marks of a diagram in which an edge is unzipped: the word of the edge is replaced by
the two words of its copies. -/
theorem marks_unzipWith_perm {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) (a b : List Mark) :
    ((unzipWith v v' a b d).marks ++ s.2.1).Perm (a ++ b ++ d.marks) := by
  unfold unzipWith
  rw [hs]
  simp only
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have h1 : (d.setStrands ((End.leg v 1, a, End.leg v' 2) ::
      (End.leg v 2, b, End.leg v' 1) :: d.strands.erase s)).marks =
      a ++ (b ++ marksOf (d.strands.erase s) d.loops) := rfl
  generalize d.setStrands ((End.leg v 1, a, End.leg v' 2) ::
      (End.leg v 2, b, End.leg v' 1) :: d.strands.erase s) = d₁ at h1 ⊢
  have e6 : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).marks = X.marks := fun X f _ => marks_mapEnds' f X
  rw [e6]
  have hp := marksOf_perm (List.perm_cons_erase hsm) d.loops
  rw [marksOf_cons, ← marks_eq] at hp
  rw [List.perm_iff_count]
  intro x
  have c0 := hp.count_eq x
  have c1 := congrArg (List.count x) h1
  have c2 := ((marks_fuse_perm (End.leg v' 1) _).trans ((marks_fuse_perm (End.leg v 2) _).trans
    ((marks_fuse_perm (End.leg v' 2) _).trans (marks_fuse_perm (End.leg v 1) d₁)))).count_eq x
  simp only [List.count_append] at c0 c1 ⊢
  omega

theorem chords_unzipWith (v v' : ℕ) (a b : List Mark) (d : Diagram σ) :
    (unzipWith v v' a b d).chords = d.chords := by
  unfold unzipWith
  split
  · rfl
  · have h : ∀ (x : Diagram σ) (f : End → End) (vs : List Bool),
        ((x.mapEnds f).setVertices vs).chords = x.chords := fun _ _ _ => rfl
    simp only
    rw [h, chords_fuse, chords_fuse, chords_fuse, chords_fuse]
    rfl

theorem hasChords_unzipFrom (v : ℕ) {d : Diagram Bool} (hd : d.HasChords) :
    (unzipFrom v d).HasChords := by
  unfold unzipFrom
  split
  · rename_i a w v' l hs
    split_ifs with h ht
    all_goals first
      | exact hd
      | (have hsm : (a, w, End.leg v' l) ∈ d.strands := List.mem_of_find?_eq_some hs
         have hs₁ : (doubleEdge v w d).1.strandFrom (End.leg v 0) =
             some (a, (doubleEdge v w d).2.1, End.leg v' l) := by
           unfold doubleEdge
           show ((d.bindMarks _).setChords _).strandFrom _ = _
           rw [show ∀ (X : Diagram Bool) cs, (X.setChords cs).strandFrom (End.leg v 0) =
             X.strandFrom (End.leg v 0) from fun _ _ => rfl, strandFrom_bindMarks, hs]
           rfl
         have hcc : (doubleEdge v w d).1.chords = (doubled v w d).1.chords := by
           have e : ∀ (X Y : Diagram Bool) (cs : List Bool),
               (X.setChords cs).chords = (Y.setChords cs).chords :=
             fun _ _ _ => rfl
           unfold doubleEdge doubled
           exact e _ _ _
         refine hasChords_compact_of_doubled hd v hsm ((chords_unzipWith _ _ _ _ _).trans hcc) ?_
         have hX := marks_unzipWith_perm hs₁ v'
         have pn : (doubleEdge v w d).2.1.Perm (doubled v w d).2.1 :=
           List.Perm.flatMap_left _ fun m _ => doubleMark_perm _ _ _ _ m
         have pf : (doubleEdge v w d).2.2.Perm (doubled v w d).2.2 :=
           List.Perm.flatMap_left _ fun m _ => doubleMark_perm _ _ _ _ m
         have pd : (doubleEdge v w d).1.marks.Perm (doubled v w d).1.marks := by
           refine (List.Perm.of_eq (marks_bindMarks _ _)).trans (List.Perm.trans ?_
             (List.Perm.of_eq (marks_bindMarks _ _).symm))
           exact List.Perm.flatMap_left _ fun m _ => doubleMark_perm _ _ _ _ m
         rw [List.perm_iff_count]
         intro x
         have c0 := (hX (doubleEdge v w d).2.1 (doubleEdge v w d).2.2).count_eq x
         have c0' := (hX (doubleEdge v w d).2.2 (doubleEdge v w d).2.1).count_eq x
         have c1 := pn.count_eq x
         have c2 := pf.count_eq x
         have c3 := pd.count_eq x
         simp only [List.count_append] at c0 c0' ⊢
         omega)
  · exact hd

/-- The operations with one input keep the chords. -/
theorem hasChords_gaussUnary (i : Op₁) {d : Diagram Bool} (hd : d.HasChords) :
    (gaussUnary i d).HasChords := by
  rcases i with (ε | k) | ε
  · show (switchWith not ε d).HasChords
    unfold switchWith
    cases d.strandAt ε with
    | none => exact hd
    | some s => exact (hasChords_switch not ε d).2 hd
  · exact hasChords_switchLoop k hd
  · show (SKTG.unzip ε d).HasChords
    unfold SKTG.unzip
    split
    · split_ifs
      · split
        · exact hasChords_unzipFrom _ hd
        · split_ifs
          · exact hasChords_unzipFrom _ hd
          · exact hd
        · exact hd
      · exact hd
    · exact hd

/-- The operations with two inputs keep the chords of valid diagrams. -/
theorem hasChords_glue (j : Op₂) {T S : Diagram σ} (hT : T.Valid) (hS : S.Valid) :
    (glue j T S).HasChords := by
  have hJ : (juxt T S).HasChords := (Valid.juxt hT hS).2
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · show (SKTG.insert ε T S).HasChords
    unfold SKTG.insert
    cases hs : T.strandAt ε with
    | none => exact hT.2
    | some s =>
      dsimp only
      split_ifs
      all_goals first
        | exact hT.2
        | (refine (hasChords_congr ((marks_fuse_perm _ _).trans ((marks_fuse_perm _ _).trans ?_))
             (by simp [chords_fuse])).2 hJ
           have hm : s ∈ (juxt T S).strands :=
             List.mem_append_left _ (List.mem_of_find?_eq_some hs)
           refine List.Perm.trans (List.Perm.of_eq ?_)
             (marksOf_perm (List.perm_cons_erase hm) (juxt T S).loops).symm
           rw [marksOf_cons]
           exact marksOf_cons _ _ _)
  · show (insertLoop k T S).HasChords
    unfold insertLoop
    cases hs : T.loops[k]? with
    | none => exact hT.2
    | some w =>
      dsimp only
      split_ifs
      all_goals first
        | exact hT.2
        | (obtain ⟨hk, hkw⟩ := List.getElem?_eq_some_iff.1 hs
           refine (hasChords_congr ((marks_fuse_perm _ _).trans ((marks_fuse_perm _ _).trans ?_))
             (by simp [chords_fuse])).2 hJ
           unfold Diagram.marks Diagram.words
           simp only [setStrands, setLoops, strands_mk, loops_mk, List.map_cons,
             List.flatten_append, List.flatten_cons, List.append_assoc]
           have hk' : k < (juxt T S).loops.length := by
             simp [juxt]
             omega
           have he : (juxt T S).loops[k] = w := by
             simp [juxt, List.getElem_append_left hk, hkw]
           have hp := (List.getElem_cons_eraseIdx_perm hk').flatten
           rw [he, List.flatten_cons] at hp
           rw [List.perm_iff_count]
           intro x
           have := hp.count_eq x
           simp only [List.count_append] at this ⊢
           omega)
  · show (union T S).HasChords
    unfold union
    split_ifs
    · exact hJ
    · exact hT.2
  · show (stick ε sg T S).HasChords
    unfold stick
    cases hs : T.strandAt ε with
    | none => exact hT.2
    | some s =>
      dsimp only
      by_cases h1 : S.ends = 1
      · rw [if_pos h1]
        generalize (if sg = true then (2 : Leg) else 1) = lS
        refine (hasChords_congr (d := juxt T S) ?_ (by rfl)).2 hJ
        set f : End → End := fun x =>
          if x = End.tangle T.ends then End.leg (T.vertices.length + S.vertices.length) lS else x
          with hf
        have hm : s ∈ ((juxt T S).mapEnds f).strands := by
          refine List.mem_map.2 ⟨s, List.mem_append_left _ (List.mem_of_find?_eq_some hs), ?_⟩
          obtain ⟨e1, e2⟩ := ne_tangle_ends hT.1 (List.mem_of_find?_eq_some hs)
          simp only [hf, if_neg e1, if_neg e2]
        have hp := marksOf_perm (List.perm_cons_erase hm) (juxt T S).loops
        rw [marksOf_cons] at hp
        exact hp.symm.trans (List.Perm.of_eq (marks_mapEnds' f (juxt T S)))
      · rw [if_neg h1]
        exact hT.2
  · show (stickLoop k sg T S).HasChords
    unfold stickLoop
    cases hs : T.loops[k]? with
    | none => exact hT.2
    | some w =>
      dsimp only
      split_ifs
      all_goals first
        | exact hT.2
        | (obtain ⟨hk, hkw⟩ := List.getElem?_eq_some_iff.1 hs
           refine (hasChords_congr (d := juxt T S) ?_ (by rfl)).2 hJ
           unfold Diagram.marks Diagram.words
           simp only [mapEnds, setStrands, strands_mk, loops_mk, List.map_cons, List.map_map,
             Function.comp_def, List.flatten_append, List.flatten_cons, List.append_assoc]
           have hk' : k < (juxt T S).loops.length := by
             simp [juxt]
             omega
           have he : (juxt T S).loops[k] = w := by
             simp [juxt, List.getElem_append_left hk, hkw]
           have hp := (List.getElem_cons_eraseIdx_perm hk').flatten
           rw [he, List.flatten_cons] at hp
           rw [List.perm_iff_count]
           intro x
           have := hp.count_eq x
           simp only [List.count_append] at this ⊢
           omega)

/-- A diagram without wens has bare skeleton. -/
theorem skeleton_of_no_wen {d : Diagram σ} (h : Mark.wen ∉ d.marks) :
    (d.skeleton : Diagram Unit) = d.reword (fun _ => []) [] := by
  have hw : ∀ w ∈ d.words, (w.filter fun x => decide (x = Mark.wen)) = [] := fun w hw =>
    List.filter_eq_nil_iff.2 fun x hx => by
      have hm : x ∈ d.marks := List.mem_flatten.2 ⟨w, hw, hx⟩
      simpa using fun e : x = Mark.wen => h (e ▸ hm)
  simp only [Diagram.skeleton, Diagram.reword]
  congr 1
  · exact List.map_congr_left fun s hs => by
      rw [hw _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  · exact List.map_congr_left fun w hw' => hw _ (List.mem_append_right _ hw')

/-- A Reidemeister move keeps the skeleton. -/
theorem relisted_skeleton_of_move {d d' : Diagram Bool} (h : Move d d') :
    Relisted (d.skeleton : Diagram Unit) d'.skeleton := by
  obtain ⟨hd, hd', h3⟩ := h
  rw [skeleton_of_no_wen hd.2.2.1, skeleton_of_no_wen hd'.2.2.1]
  have hsame : ∀ {X : Diagram Unit}, X = d.reword (fun _ => []) [] →
      Relisted (d.reword (fun _ => []) ([] : List Unit)) X := fun e =>
    e ▸ ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, rfl⟩
  rcases h3 with h | ⟨a, -, b, -, rfl⟩ | ⟨c, -, -, rfl⟩ | ⟨a, -, b, -, -, -, -, rfl⟩ |
    ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ | ⟨up, v, -, l, c, -, -, rfl⟩
  · refine ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2.1.map _, ?_⟩
    have hl : d'.loops.length = d.loops.length := by simpa using congrArg List.length h.2.2.2.2.2
    simp only [loops_reword]
    rw [List.map_const', List.map_const', hl]
  all_goals refine hsame ?_
  · simp [Diagram.reword, swapChords, mapMarks, Function.comp_def]
  · simp [Diagram.reword, swapMarks, mapMarks, Function.comp_def]
  · simp [Diagram.reword, removeChords, compact, mapMarks, Function.comp_def]
  · simp [Diagram.reword, swapMarks, mapMarks, Function.comp_def]
  · have hins : ∀ (ε : End) (m : Mark) (X : Diagram Bool),
        (Diagram.insertAt ε m X).reword (fun _ => []) ([] : List Unit) =
          X.reword (fun _ => []) [] := fun ε m X => by
      simp only [Diagram.reword, Diagram.insertAt, setStrands, strands_mk, loops_mk, ends_mk,
        vertices_mk, caps_mk, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply]
      by_cases h1 : t.1 = ε
      · rw [if_pos h1]
      · by_cases h2 : t.2.2 = ε
        · rw [if_neg h1, if_pos h2]
        · rw [if_neg h1, if_neg h2]
    have hset : ∀ (cs : List Bool) (X : Diagram Bool),
        (X.setChords cs).reword (fun _ => []) ([] : List Unit) = X.reword (fun _ => []) [] :=
      fun _ _ => rfl
    simp only [slide]
    rw [hset, hins, hins]
    simp [Diagram.reword, bindMarks, Function.comp_def]

end SKTG

end WFoamB
