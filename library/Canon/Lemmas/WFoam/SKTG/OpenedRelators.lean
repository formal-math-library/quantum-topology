import Canon.Lemmas.WFoam.SKTG.Opened

/-!
# `α` descends to arrow diagrams with the closed components cut open

Cutting the closed components open commutes with changes of the marks and with placing a mark
at a vertex, and a change of the starting point of a component is a slide across its pair of
ends. So `α`, followed by the cut and the quotient by the slides, sends the relations of chord
diagrams to zero.

## Main results

* `WFoamB.ArrowSpace.toOpened_of_rotated`: the starting points of the components do not
  matter.
* `WFoamB.ArrowSpace.openedAlpha_eq_of_mk_eq`: `openedAlpha` depends only on the class.
-/

namespace WFoamB

open Diagram SKTG IsFoamOf ArrowFlow

namespace Diagram

variable {σ : Type}

/-- The strands of the opened components have the new tangle ends as their ends. -/
theorem flatMap_pairs_perm (n v c : ℕ) (l : List (List Mark)) :
    (skelEnds n v c ++ (l.zipIdx.map fun a =>
      ((End.tangle (n + 2 * a.2 + 1), a.1, End.tangle (n + 2 * a.2)) : Strand)).flatMap
        fun s => [s.1, s.2.2]).Perm (skelEnds (n + 2 * l.length) v c) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l w ih =>
    simp only [List.zipIdx_append, List.map_append, List.flatMap_append, List.zipIdx_singleton,
      List.map_singleton, List.flatMap_singleton, Nat.zero_add, List.length_append,
      List.length_singleton, ← List.append_assoc]
    refine (ih.append_right _).trans ?_
    rw [show n + 2 * (l.length + 1) = n + 2 * l.length + 1 + 1 by ring]
    simp only [skelEnds, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc ([_] : List End) [_], ← List.append_assoc]
    refine List.perm_append_comm.trans ?_
    exact (List.Perm.swap _ _ _).append_right _

/-- Opening the closed components gives a valid diagram. -/
theorem valid_openLoops {d : Diagram σ} (hd : d.Valid) : (openLoops d).Valid := by
  refine ⟨?_, ((marks_openLoops_perm d).filter _).trans hd.2⟩
  simp only [strandEnds, openLoops, strands_mk, List.flatMap_append, skeletonEnds_eq, ends_mk,
    vertices_mk, caps_mk]
  refine (hd.1.append_right _).trans ?_
  rw [← List.length_reverse (as := d.loops)]
  exact flatMap_pairs_perm d.ends _ _ d.loops.reverse

/-- Opening the closed components commutes with renaming the marks. -/
theorem openLoops_mapMarks (f : Mark → Mark) (d : Diagram σ) :
    openLoops (d.mapMarks f) = (openLoops d).mapMarks f := by
  rw [ChordRel.mapMarks_eq_bindMarks, openLoops_bindMarks, ChordRel.mapMarks_eq_bindMarks]

/-- Opening the closed components commutes with placing a mark at a leg. -/
theorem openLoops_insertAt (v : ℕ) (l : Leg) (m : Mark) (d : Diagram σ) :
    openLoops (d.insertAt (End.leg v l) m) = (openLoops d).insertAt (End.leg v l) m := by
  have ht : ∀ i, End.tangle i ≠ End.leg v l := fun i h => by cases h
  simp only [openLoops, insertAt, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk, List.map_append, List.map_map]
  congr 2

/-- The legs keep their directions when the closed components are opened. -/
theorem isOut_openLoops (v : ℕ) (l : Leg) (d : Diagram σ) :
    (openLoops d).isOut (End.leg v l) = d.isOut (End.leg v l) := by
  have ht : ∀ i, End.tangle i ≠ End.leg v l := fun i h => by cases h
  simp only [isOut, strandInto, openLoops, strands_mk, List.find?_append, Option.isSome_or]
  rw [Bool.or_eq_left_iff_imp]
  intro h
  obtain ⟨s, hs, he⟩ := List.find?_isSome.1 h
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
  exact absurd (of_decide_eq_true he) (ht _)

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- Starting one component one mark later is a slide across its pair of ends. -/
theorem toOpened_of_rotate_one {n c : ℕ} {vs : List Bool} {S : List Strand}
    {L₁ L₂ : List (List Mark)} {x : Mark} {w : List Mark} {cs : List Unit} (hn : 0 < n)
    (hd : (Diagram.mk n vs c S (L₁ ++ (x :: w) :: L₂) cs).Valid)
    (hw : (Diagram.mk n vs c S (L₁ ++ (x :: w) :: L₂) cs).WenFree) :
    toOpened K (of K true (openLoops (Diagram.mk n vs c S (L₁ ++ (x :: w) :: L₂) cs))) =
      toOpened K (of K true
        (openLoops (Diagram.mk n vs c S (L₁ ++ (w ++ [x]) :: L₂) cs))) := by
  let pair : List Mark × ℕ → Strand := fun a =>
    (End.tangle (n + 2 * a.2 + 1), a.1, End.tangle (n + 2 * a.2))
  let P := S ++ L₂.reverse.zipIdx.map pair
  let Q := (L₁.reverse.zipIdx (L₂.length + 1)).map pair
  let k := n + 2 * L₂.length
  let N := n + 2 * (L₁.length + (L₂.length + 1))
  have shape : ∀ u : List Mark, openLoops (Diagram.mk n vs c S (L₁ ++ u :: L₂) cs) =
      Diagram.mk N vs c (P ++ (End.tangle (k + 1), u, End.tangle k) :: Q) [] cs := fun u => by
    simp [openLoops, P, Q, pair, N, k, List.zipIdx_append, List.zipIdx_cons]
  rw [shape, shape]
  set D := Diagram.mk N vs c (P ++ (End.tangle (k + 1), x :: w, End.tangle k) :: Q)
    ([] : List (List Mark)) cs with hD
  have hv : D.Valid := by
    rw [hD, ← shape]
    exact valid_openLoops hd
  have hwf : D.WenFree := by
    rw [hD, ← shape]
    exact fun h => hw ((marks_openLoops_perm _).mem_iff.1 h)
  have hxw : x ≠ Mark.wen := fun h => hwf (Diagram.mem_marks.2 (Or.inl
    ⟨_, List.mem_append_right _ List.mem_cons_self, by simp [h]⟩))
  -- the two ends occur only on the strand of the component, the mark only once
  have hnd : D.strandEnds.Nodup := by
    exact HasSkeleton.nodup_strandEnds hv.1
  have hsplit : D.strandEnds = P.flatMap (fun s => [s.1, s.2.2]) ++
      [End.tangle (k + 1), End.tangle k] ++ Q.flatMap fun s => [s.1, s.2.2] := by
    simp [hD, strandEnds]
  rw [hsplit] at hnd
  have hdis : ∀ s ∈ P ++ Q, ∀ e, e = s.1 ∨ e = s.2.2 →
      e ≠ End.tangle (k + 1) ∧ e ≠ End.tangle k := fun s hs e he => by
    have h1 := ((List.perm_append_comm (l₁ := P.flatMap fun s => [s.1, s.2.2])
      (l₂ := [End.tangle (k + 1), End.tangle k])).append_right _).nodup_iff.1 hnd
    rw [List.append_assoc, ← List.flatMap_append] at h1
    have h2 : e ∈ (P ++ Q).flatMap fun s => [s.1, s.2.2] :=
      List.mem_flatMap.2 ⟨s, hs, by simpa using he⟩
    have h3 : e ∉ [End.tangle (k + 1), End.tangle k] := fun h =>
      (List.nodup_append.1 h1).2.2 e h e h2 rfl
    simpa using h3
  have hmnd : D.marks.Nodup := by
    have h := hv.2
    rw [show (D.marks.filter fun a => decide (a ≠ Mark.wen)) = D.marks from
      List.filter_eq_self.2 fun a ha => decide_eq_true fun e => hwf (e ▸ ha)] at h
    exact h.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hms : D.marks = (P.map fun s => s.2.1).flatten ++ x :: (w ++
      (Q.map fun s => s.2.1).flatten) := by
    simp [hD, Diagram.marks, Diagram.words]
  rw [hms, List.nodup_middle, List.nodup_cons] at hmnd
  have hfix : ∀ u : List Mark, x ∉ u → u.flatMap (rmF x) = u := fun u hu => by
    rw [flatMap_rmF]
    exact List.filter_eq_self.2 fun a ha => decide_eq_true fun e : a = x => hu (e ▸ ha)
  have hPQ : ∀ s ∈ P ++ Q, rmS x s = s := fun s hs => by
    have : x ∉ s.2.1 := fun hx => hmnd.1 <| by
      rcases List.mem_append.1 hs with hs | hs
      · exact List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hs, hx⟩)
      · exact List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hs, hx⟩))
    simp [rmS, hfix _ this]
  have hrm : D.bindMarks (rmF x) =
      Diagram.mk N vs c (P ++ (End.tangle (k + 1), w, End.tangle k) :: Q) [] cs := by
    have e : (D.bindMarks (rmF x)).strands = D.strands.map (rmS x) := rfl
    conv_lhs => rw [← mk_eta (D.bindMarks (rmF x)), e]
    rw [hD]
    simp only [strands_mk, List.map_append, List.map_cons]
    rw [List.map_congr_left (g := id) fun s hs => hPQ s (List.mem_append_left _ hs),
      List.map_congr_left (g := id) fun s hs => hPQ s (List.mem_append_right _ hs)]
    simp [rmS, Diagram.bindMarks, setStrands, setLoops, List.flatMap_cons,
      show rmF x x = [] from if_pos rfl,
      hfix w fun h => hmnd.1 (List.mem_append_right _ (List.mem_append_left _ h))]
  have hedit : ∀ (f : Strand → Strand), (∀ s ∈ P ++ Q, f s = s) →
      (P ++ (End.tangle (k + 1), w, End.tangle k) :: Q).map f =
        P ++ f (End.tangle (k + 1), w, End.tangle k) :: Q := fun f hf => by
    rw [List.map_append, List.map_cons,
      List.map_congr_left (g := id) fun s hs => hf s (List.mem_append_left _ hs),
      List.map_congr_left (g := id) fun s hs => hf s (List.mem_append_right _ hs), List.map_id,
      List.map_id]
  have hpre : prependAt (End.tangle (k + 1)) x (D.bindMarks (rmF x)) = D := by
    rw [hrm, hD]
    simp only [prependAt, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk,
      caps_mk, chords_mk]
    rw [hedit _ fun s hs => if_neg (hdis s hs _ (Or.inl rfl)).1, if_pos rfl]
  have happ : appendAt (End.tangle k) x (D.bindMarks (rmF x)) =
      Diagram.mk N vs c (P ++ (End.tangle (k + 1), w ++ [x], End.tangle k) :: Q) [] cs := by
    rw [hrm]
    simp only [appendAt, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
      chords_mk]
    rw [hedit _ fun s hs => if_neg (hdis s hs _ (Or.inr rfl)).2, if_pos rfl]
  have hk : k + 2 ≤ D.ends := by simp [hD, k, N]; omega
  have h1 : D.isOut (End.tangle k) = true :=
    isOut_iff.2 (List.mem_map.2 ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩)
  have h2 : D.isOut (End.tangle (k + 1)) = false := Bool.eq_false_iff.2 fun h => by
    obtain ⟨s, hs, he⟩ := List.mem_map.1 (isOut_iff.1 h)
    rcases List.mem_append.1 hs with hs | hs
    · exact (hdis s (List.mem_append_left _ hs) _ (Or.inr rfl)).1 he
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd (ChordRel.tangle_inj.1 he) (by omega)
      · exact (hdis s (List.mem_append_right _ hs) _ (Or.inr rfl)).1 he
  have hs := toOpened_slide K hv hwf (k := k) (by omega) hk
    ⟨L₁.length + 1, by simp [hD, k, N]; omega⟩ h1 h2 (m := x)
    (hms ▸ List.mem_append_right _ List.mem_cons_self)
  rw [hpre, happ] at hs
  exact hs.symm

/-- **The starting points of the closed components do not matter** after cutting them open. -/
theorem toOpened_of_rotated {n c : ℕ} {vs : List Bool} {S : List Strand}
    {L L' : List (List Mark)} {cs : List Unit} (hn : 0 < n)
    (hd : (Diagram.mk n vs c S L cs).Valid) (hw : (Diagram.mk n vs c S L cs).WenFree)
    (h : L'.map (fun u : List Mark => (u : Cycle Mark)) = L.map fun u : List Mark => (u : Cycle Mark)) :
    toOpened K (of K true (openLoops (Diagram.mk n vs c S L cs))) =
      toOpened K (of K true (openLoops (Diagram.mk n vs c S L' cs))) := by
  suffices key : ∀ L L' : List (List Mark), List.Forall₂ List.IsRotated L' L → ∀ L₁,
      (Diagram.mk n vs c S (L₁ ++ L) cs).Valid → (Diagram.mk n vs c S (L₁ ++ L) cs).WenFree →
      toOpened K (of K true (openLoops (Diagram.mk n vs c S (L₁ ++ L) cs))) =
        toOpened K (of K true (openLoops (Diagram.mk n vs c S (L₁ ++ L') cs))) by
    refine key L L' (List.forall₂_iff_get.2 ⟨by simpa using congrArg List.length h, ?_⟩) [] hd hw
    intro i h1 h2
    have := List.getElem_map (f := fun u : List Mark => (u : Cycle Mark)) (l := L') (i := i)
      (h := by simpa using h1)
    exact Cycle.coe_eq_coe.1 (this.symm.trans ((List.getElem_of_eq h _).trans (by simp)))
  intro L L' hLL'
  induction hLL' with
  | nil => intros; rfl
  | @cons u' u R' R hu _ ih =>
    intro L₁ hv hwf
    -- the loops after changing one of them
    have hperm : ∀ v : List Mark, v.Perm u →
        (Diagram.mk n vs c S (L₁ ++ v :: R) cs).marks.Perm
          (Diagram.mk n vs c S (L₁ ++ u :: R) cs).marks := fun v hvu => by
      simp only [Diagram.marks, Diagram.words, strands_mk, loops_mk, List.flatten_append,
        List.flatten_cons]
      exact ((hvu.append_right _).append_left _).append_left _
    have hval : ∀ v : List Mark, v.Perm u → (Diagram.mk n vs c S (L₁ ++ v :: R) cs).Valid ∧
        (Diagram.mk n vs c S (L₁ ++ v :: R) cs).WenFree := fun v hvu =>
      ⟨⟨hv.1, ((hperm v hvu).filter _).trans hv.2⟩, fun h => hwf ((hperm v hvu).mem_iff.1 h)⟩
    have hrot : ∀ r, toOpened K (of K true (openLoops (Diagram.mk n vs c S (L₁ ++ u :: R) cs))) =
        toOpened K (of K true
          (openLoops (Diagram.mk n vs c S (L₁ ++ u.rotate r :: R) cs))) := by
      intro r
      induction r with
      | zero => rw [List.rotate_zero]
      | succ r ihr =>
        rw [ihr, ← List.rotate_rotate u r 1]
        obtain ⟨hv', hw'⟩ := hval _ (List.rotate_perm u r)
        generalize u.rotate r = z at hv' hw' ⊢
        rcases z with - | ⟨x, w⟩
        · rfl
        · rw [List.rotate_cons_succ, List.rotate_zero]
          exact toOpened_of_rotate_one K hn hv' hw'
    obtain ⟨r, hr⟩ := hu.symm
    rw [hrot r, hr]
    obtain ⟨hv', hw'⟩ := hval u' hu.perm
    have := ih (L₁ ++ [u']) (by simpa using hv') (by simpa using hw')
    simpa using this

variable {K}

/-- Directing the chords and cutting the components open respects the relations. -/
theorem respects_openedOrient (F : Diagram Unit → ℕ → Bool)
    (hF : ∀ d d' : Diagram Unit, d'.vertices = d.vertices →
      (∀ ε, (d'.strandFrom ε).isSome = (d.strandFrom ε).isSome) → F d' = F d) :
    ChordRel.Respects K fun d => toOpened K (mk K true
      (Orientation.orientSum K (openLoops (relabel (F d) d)))) := by
  have hshape : ∀ {d d' : Diagram Unit}, ChordRel.SameShape d d' → F d' = F d := fun {d d'} h =>
    hF d d' h.2.1 (Orientation.isSome_strandFrom_of_sameShape h)
  have hsum : ∀ (T : ℕ → Bool) (ts : List (ℤ × Diagram Unit)),
      ChordRel.evalTerms K
          (fun e => toOpened K (mk K true (Orientation.orientSum K (openLoops (relabel T e))))) ts =
        toOpened K (mk K true (Orientation.orientTerms K
          (ts.map fun t => (t.1, openLoops (relabel T t.2))))) := by
    intro T ts
    rw [Orientation.orientTerms, map_list_sum, map_list_sum, ChordRel.evalTerms, List.map_map,
      List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, map_smul]
  have hmap : ∀ (T : ℕ → Bool) (g : Mark → Mark) (d : Diagram Unit),
      openLoops (relabel T (d.mapMarks g)) = (openLoops (relabel T d)).mapMarks g := fun T g d => by
    rw [ChordRel.mapMarks_eq_bindMarks, relabel_bindMarks, openLoops_bindMarks,
      ChordRel.mapMarks_eq_bindMarks]
  refine ⟨fun d d' _ hd hd' h => ?_, fun d a b _ hd ha hb hab => ?_,
    fun d v m _ hd hv hm => ?_⟩
  · show toOpened K (mk K true (Orientation.orientSum K (openLoops (relabel (F d) d)))) =
      toOpened K (mk K true (Orientation.orientSum K (openLoops (relabel (F d') d'))))
    rw [hshape h.sameShape]
    have hf := valid_relabel (F d) hd.1
    have hf' := valid_relabel (F d) hd'.1
    rcases h with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (ChordRel.relisted_iff d d').1 h
      rw [Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum, map_sum,
        show (openLoops (relabel (F d) d')).chords.length =
          (openLoops (relabel (F d) d)).chords.length from congrArg List.length h4]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← openLoops_mapMarks, ← openLoops_mapMarks]
      set g := (relabel (F d) d).mapMarks (flipMark T) with hg
      set g' := (relabel (F d) d').mapMarks (flipMark T) with hg'
      have hgv : g.Valid := Orientation.valid_flip hf T
      have hgw : g.WenFree := fun hm => by
        rw [hg, marks_mapMarks] at hm
        obtain ⟨z, hz, hzw⟩ := List.mem_map.1 hm
        have e : (relabel (F d) d).marks = d.marks :=
          congrArg List.flatten (words_mapEnds _ d)
        exact Orientation.flipMark_ne_wen T (hd.ne_wen (e ▸ hz)) hzw
      have hgn : 0 < g.ends := by
        show 0 < d.ends
        rcases hd.2.2.2 with e | e <;> omega
      have e0 : toOpened K (of K true (openLoops g)) = toOpened K (of K true
          (openLoops (Diagram.mk g.ends g.vertices g.caps g.strands g'.loops g.chords))) := by
        conv_lhs => rw [← mk_eta g]
        refine toOpened_of_rotated K hgn (by rwa [mk_eta]) (by rwa [mk_eta]) ?_
        simp only [hg, hg', Diagram.mapMarks, setStrands, setLoops, loops_mk, List.map_map]
        have h6' : (relabel (F d) d').loops = d'.loops ∧ (relabel (F d) d).loops = d.loops :=
          ⟨rfl, rfl⟩
        rw [h6'.1, h6'.2]
        simpa [List.map_map, Function.comp_def, Cycle.map_coe] using
          congrArg (List.map (Cycle.map (flipMark T))) h6
      rw [e0]
      have hlen : g'.loops.length = g.loops.length := by
        simp only [hg, hg', Diagram.mapMarks, setStrands, setLoops, loops_mk, List.length_map]
        exact (List.length_map _).symm.trans ((congrArg List.length h6).trans (List.length_map _))
      have hgv' : g'.Valid := Orientation.valid_flip hf' T
      have hst : g'.strands.Perm g.strands := (h5.map _).map _
      have hmid : (Diagram.mk g.ends g.vertices g.caps g.strands g'.loops g.chords).Valid := by
        refine ⟨hgv.1, ((List.Perm.filter _ ?_).trans hgv'.2).trans (List.Perm.of_eq ?_)⟩
        · simp only [Diagram.marks, Diagram.words, strands_mk, loops_mk, List.flatten_append]
          exact ((hst.symm.map _).flatten).append_right _
        · rw [chords_mk, show g'.chords = g.chords from h4]
      refine congrArg (toOpened K) (of_eq_of_same K true (valid_openLoops hmid)
        (valid_openLoops hgv') ?_)
      refine ⟨?_, ?_, h3, h4, ?_, List.Perm.refl _⟩
      · simp only [openLoops, ends_mk, loops_mk]
        rw [show g'.ends = g.ends from h1]
      · exact congrArg (fun V : List Bool => (List.range V.length).map (F d)) h2
      · simp only [openLoops, strands_mk, loops_mk, ends_mk]
        rw [show g'.ends = g.ends from h1]
        exact hst.append_right _
    · rw [hmap]
      refine congrArg (toOpened K) (Orientation.mk_orientSum_renumber (valid_openLoops hf) ?_)
      rw [← hmap]
      exact valid_openLoops hf'
    · rw [swapMarks, hmap]
      exact congrArg (fun x => toOpened K (mk K true x))
        (Orientation.orientSum_swap (valid_openLoops hf) c).symm
  · rw [ChordRel.evalTerms_congr (G := fun e => toOpened K (mk K true
        (Orientation.orientSum K (openLoops (relabel (F d) e))))) fun t ht => by
        rw [hshape (ChordRel.of_mem_fourTTerms hd ha hb hab ht).2],
      hsum]
    have e : ((ArrowRel.fourTTerms d a b).map fun t => (t.1, openLoops (relabel (F d) t.2))) =
        ArrowRel.fourTTerms (openLoops (relabel (F d) d)) a b := by
      simp only [ArrowRel.fourTTerms, ArrowRel.reattach, List.map_cons, List.map_nil,
        relabel_bindMarks, openLoops_bindMarks]
    rw [e, Orientation.mk_orientSum_fourT (valid_openLoops (valid_relabel _ hd.1)) ha hb hab,
      map_zero]
  · rw [ChordRel.evalTerms_congr (G := fun e => toOpened K (mk K true
        (Orientation.orientSum K (openLoops (relabel (F d) e))))) fun t ht => by
        rw [hshape (ChordRel.of_mem_viTerms hd hv hm ht).2],
      hsum]
    have e : ((ArrowRel.viTerms (relabel (F d) d) v m).map fun t => (t.1, openLoops t.2)) =
        ArrowRel.viTerms (openLoops (relabel (F d) d)) v m := by
      unfold ArrowRel.viTerms
      rw [List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply, isOut_openLoops, openLoops_insertAt, openLoops_bindMarks]
    have hperm : Orientation.orientTerms K
        ((ArrowRel.viTerms d v m).map fun t => (t.1, openLoops (relabel (F d) t.2))) =
        Orientation.orientTerms K (ArrowRel.viTerms (openLoops (relabel (F d) d)) v m) := by
      rw [← e]
      refine (List.Perm.map _ ?_).sum_eq
      refine List.Perm.trans (List.Perm.of_eq ?_)
        ((Orientation.relabel_viTerms_perm (F d) d v m).map fun t => (t.1, openLoops t.2))
      rw [List.map_map]
      rfl
    rw [hperm, Orientation.mk_orientSum_vi (valid_openLoops (valid_relabel _ hd.1)) ?_ ?_
      (hd.ne_wen hm), map_zero]
    · change v < ((List.range d.vertices.length).map (F d)).length
      simpa using hv
    · refine (marks_openLoops_perm _).mem_iff.2 ?_
      have e' : (relabel (F d) d).marks = d.marks :=
        congrArg List.flatten (words_mapEnds (flipEnd (F d)) d)
      rwa [e']

/-- **`α` with the components cut open depends only on the class** of the chord combination. -/
theorem openedAlpha_eq_of_mk_eq {c c' : ChordRel.Diag →₀ K}
    (h : ChordSpace.mk K c = ChordSpace.mk K c') : openedAlpha K c = openedAlpha K c' := by
  rw [← sub_eq_zero, ← map_sub]
  exact (respects_openedOrient (K := K) foamType fun d d' hv hs => by
      funext v
      unfold foamType
      rw [hv, hs, hs]).map_eq_zero (fun d : ChordRel.Diag => toOpened K
    (mk K true (Orientation.orientSum K (openLoops (toFoam d.1))))) (fun _ => rfl)
    ((Submodule.Quotient.eq _).1 h)

end ArrowSpace

end WFoamB
