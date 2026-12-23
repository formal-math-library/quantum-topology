import Canon.Lemmas.WFoam.Reversal.Congruence
import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.Symbol.WenPairs
import Canon.Lemmas.WFoam.Symbol.Generated

/-!
# A wen at every tangle end, in general

A wen next to every tangle end changes a valid foam diagram into its wenjugate, the diagram with
all signs of crossings and all types of vertices changed, also when the diagram has wens already
(`WFoamB.cong_wenAtEnds_wenjugate`). So this operation respects the congruence of w-tangled foams
(`WFoamB.Cong.wenAtEnds`) and the congruence of their skeleta
(`WFoamB.Cong.wenAtEnds_forget`).
-/

namespace WFoamB

open WFoamB.Diagram

variable {κ : Type} {u : κ → Diagram Bool → Diagram Bool}

/-- Changing the words and the chords of a disjoint union. -/
theorem juxt_reword {φ : List Mark → List Mark}
    (hφ : ∀ (m : ℕ → ℕ) (w : List Mark), φ (w.map (Mark.map m)) = (φ w).map (Mark.map m))
    (a b : Diagram Bool) {ca cb : List Bool} (hc : ca.length = a.chords.length) :
    Diagram.juxt (a.reword φ ca) (b.reword φ cb) = (Diagram.juxt a b).reword φ (ca ++ cb) := by
  unfold Diagram.juxt reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_append,
    List.map_map, hc]
  refine congrArg₂ (fun S L => Diagram.mk _ _ _ (_ ++ S) (_ ++ L) _) ?_ ?_
  · exact List.map_congr_left fun s _ => Prod.ext rfl (Prod.ext (hφ _ _).symm rfl)
  · exact List.map_congr_left fun w _ => (hφ _ _).symm

/-- A wen before and after a mark. -/
def wrapMark (x : Mark) : List Mark :=
  [Mark.wen, x, Mark.wen]

/-- Wens around the marks keep the passages of a word. -/
theorem filter_flatMap_wrapMark (w : List Mark) :
    (w.flatMap wrapMark).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases hx : x = Mark.wen <;> simp [wrapMark, hx]

/-- Replacing the chords is a change of the words by the identity. -/
theorem setChords_eq_reword (d : Diagram Bool) (cs : List Bool) :
    d.setChords cs = d.reword id cs :=
  ext_of rfl rfl rfl (List.map_id _).symm (List.map_id _).symm rfl

/-- Changing all the signs of the crossings keeps a diagram valid. -/
theorem valid_setChords_not {d : Diagram Bool} (hd : d.Valid) :
    (d.setChords (d.chords.map not)).Valid :=
  ⟨hd.1, (hasChords_congr (d := d) (d' := d.setChords (d.chords.map not)) (List.Perm.refl _)
    (List.length_map _)).2 hd.2⟩

/-- **Wens around all the marks change all the signs**: a valid foam diagram with a wen before and
after every mark is congruent to the diagram with the signs of all its crossings changed. -/
theorem cong_wrapMark {d : Diagram Bool} (hd : d.Valid) :
    Cong WRel u (d.reword (fun w => w.flatMap wrapMark) d.chords)
      (d.setChords (d.chords.map not)) := by
  have hv : ∀ {d : Diagram Bool}, d.Valid →
      (d.reword (fun w => w.flatMap wrapMark) d.chords).Valid := fun hd =>
    hd.mapWords fun w => .of_eq (filter_flatMap_wrapMark w)
  have hn : ∀ (m : ℕ → ℕ) (w : List Mark), (w.map (Mark.map m)).flatMap wrapMark =
      (w.flatMap wrapMark).map (Mark.map m) := fun m w => by
    rw [List.flatMap_map, List.map_flatMap]
    rfl
  have hcl : ClosedUnderGluing fun d : Diagram Bool =>
      Cong WRel u (d.reword (fun w => w.flatMap wrapMark) d.chords)
        (d.setChords (d.chords.map not)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d d' hd hd' h hP
      have e : d'.chords = d.chords := h.2.2.2.1
      have h1 : Same (d.reword (fun w => w.flatMap wrapMark) d.chords)
          (d'.reword (fun w => w.flatMap wrapMark) d'.chords) := by
        rw [e]
        exact h.reword_flatMap wrapMark d.chords
      have h2 : Same (d.setChords (d.chords.map not)) (d'.setChords (d'.chords.map not)) :=
        ⟨h.1, h.2.1, h.2.2.1, congrArg (List.map not) e, h.2.2.2.2⟩
      exact Cong.trans _ _ (Cong.symm _ _ (Cong.of _ _ (Or.inl ⟨hv hd, hv hd', Or.inl h1⟩)))
        (Cong.trans _ _ hP (Cong.of _ _ (Or.inl ⟨valid_setChords_not hd, valid_setChords_not hd',
          Or.inl h2⟩)))
    · intro a b ha hb hPa hPb
      have e1 := juxt_reword hn a b (ca := a.chords) (cb := b.chords) rfl
      have e2 := juxt_reword (φ := id) (fun _ _ => rfl) a b (ca := a.chords.map not)
        (cb := b.chords.map not) (List.length_map _)
      rw [← setChords_eq_reword, ← setChords_eq_reword, ← setChords_eq_reword,
        ← List.map_append] at e2
      change Cong WRel u ((Diagram.juxt a b).reword _ (a.chords ++ b.chords))
        ((Diagram.juxt a b).setChords ((a.chords ++ b.chords).map not))
      rw [← e1, ← e2]
      exact Cong.juxt_of_valid (hv ha) (valid_setChords_not ha) (hv hb) (valid_setChords_not hb)
        hPa hPb
    · intro ins out D d hd _ hP
      have e1 := rewire_reword (fun w => w.flatMap wrapMark) d.chords rfl
        (fun u v => List.flatMap_append) D d
      have e2 := rewire_reword id (d.chords.map not) rfl (fun _ _ => rfl) D d
      rw [← setChords_eq_reword, ← setChords_eq_reword] at e2
      change Cong WRel u ((Diagram.rewire D d).reword _ (Diagram.rewire D d).chords)
        ((Diagram.rewire D d).setChords ((Diagram.rewire D d).chords.map not))
      rw [chords_rewire, ← e1, ← e2]
      exact Cong.rewire_of_valid D (hv hd) (valid_setChords_not hd) ((hv hd).rewire D)
        ((valid_setChords_not hd).rewire D) hP
    · exact Cong.refl _ _ _
    · intro s
      have h1 : Cong WRel u ((crossing s : Diagram Bool).reword (fun w => w.flatMap wrapMark) [s])
          (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.wen], End.tangle 2),
            (End.tangle 1, [Mark.under 0, Mark.wen, Mark.wen], End.tangle 3)] [] [s]) :=
        Cong.of _ _ (by cases s <;> decide)
      have h2 : Cong WRel u
          (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.wen], End.tangle 2),
            (End.tangle 1, [Mark.under 0, Mark.wen, Mark.wen], End.tangle 3)] [] [s])
          (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.wen, Mark.wen], End.tangle 2),
            (End.tangle 1, [Mark.under 0, Mark.wen, Mark.wen], End.tangle 3)] [] [!s]) :=
        Cong.of _ _ (by cases s <;> decide)
      have h3 : Cong WRel u
          (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.wen, Mark.wen], End.tangle 2),
            (End.tangle 1, [Mark.under 0, Mark.wen, Mark.wen], End.tangle 3)] [] [!s])
          (crossing !s) :=
        Cong.of _ _ (by cases s <;> decide)
      exact Cong.trans _ _ h1 (Cong.trans _ _ h2 h3)
    · intro t a b c
      have e : (vertexOf t a b c : Diagram Bool).reword (fun w => w.flatMap wrapMark)
          ([] : List Bool) = (vertexOf t a b c : Diagram Bool).setChords [] := by
        cases t <;> cases a <;> cases b <;> cases c <;> rfl
      exact e ▸ Cong.refl _ _ _
    · exact Cong.refl _ _ _
    · exact Cong.refl _ _ _
  refine hcl.of_valid hd (Or.inl ?_)
  exact Cong.of _ _ (by decide)

/-- Two wens after every mark cancel. -/
theorem cancelWens_flatMap_pairs (t : List Mark) : ∀ w : List Mark,
    cancelWens (w.flatMap (fun x => [x, Mark.wen, Mark.wen]) ++ t) = cancelWens (w ++ t)
  | [] => rfl
  | x :: w => by
    change consCancel x (cancelWens (Mark.wen :: Mark.wen :: (w.flatMap _ ++ t))) =
      consCancel x (cancelWens (w ++ t))
    rw [cancelWens_pair, cancelWens_flatMap_pairs t w]

/-- Wens around the marks are wens after the marks, shifted by one place. -/
theorem flatMap_wrapMark_append : ∀ w : List Mark, w.flatMap wrapMark ++ [Mark.wen] =
    Mark.wen :: w.flatMap fun x => [x, Mark.wen, Mark.wen]
  | [] => rfl
  | x :: w => by
    have ih := flatMap_wrapMark_append w
    change Mark.wen :: x :: Mark.wen :: (w.flatMap wrapMark ++ [Mark.wen]) = _
    rw [ih]
    rfl

/-- Wens around the marks cancel down to one wen at each end of the word. -/
theorem cancelWens_flatMap_wrapMark (w : List Mark) :
    cancelWens (w.flatMap wrapMark) = cancelWens ([Mark.wen] ++ w ++ [Mark.wen]) := by
  have h1 : cancelWens (w.flatMap wrapMark) =
      cancelWens (w.flatMap wrapMark ++ [Mark.wen, Mark.wen]) := by
    unfold cancelWens
    rw [List.foldr_append]
    rfl
  have h2 : w.flatMap wrapMark ++ [Mark.wen, Mark.wen] =
      Mark.wen :: (w.flatMap (fun x => [x, Mark.wen, Mark.wen]) ++ [Mark.wen]) := by
    rw [← List.cons_append, ← flatMap_wrapMark_append, List.append_assoc]
    rfl
  rw [h1, h2]
  exact congrArg (consCancel Mark.wen) (cancelWens_flatMap_pairs _ w)

/-- On a closed component, wens around the marks are wens after the marks. -/
theorem isRotated_flatMap_wrapMark (w : List Mark) :
    (w.flatMap wrapMark).IsRotated (w.flatMap fun x => [x, Mark.wen, Mark.wen]) := by
  cases w with
  | nil => exact List.IsRotated.refl _
  | cons x w =>
    have h := flatMap_wrapMark_append (x :: w)
    rw [List.flatMap_cons] at h
    exact ⟨1, (List.cons.inj h).2⟩

/-- A wen next to every tangle end is the twist of the diagram at its tangle ends. -/
theorem wenAtEnds_eq_twist (d : Diagram Bool) : d.wenAtEnds = twist (potOf true [] []) d := by
  have hat : ∀ ε : End, ε.isTangle = potOf true [] [] ε := by
    intro ε
    induction ε using End.cases' with
    | tangle i => rfl
    | leg v l => rfl
    | cap k => rfl
  refine ext_of rfl ?_ rfl ?_ rfl rfl
  · change d.vertices = twistTypes (potOf true [] []) d.vertices
    refine List.ext_getElem (by rw [length_twistTypes]) fun i h1 h2 => ?_
    rw [getElem_twistTypes _ _ h1, potOf_leg]
    simp
  · refine List.map_congr_left fun s _ => ?_
    rw [hat, hat]

/-- A wen next to every tangle end keeps a diagram valid. -/
theorem valid_wenAtEnds {d : Diagram Bool} (hd : d.Valid) : d.wenAtEnds.Valid := by
  rw [wenAtEnds_eq_twist]
  exact hd.twist _

/-- **A wen next to every tangle end is wenjugation**: a valid foam diagram with a wen put next to
every tangle end is congruent to its wenjugate, the diagram with all signs of crossings and all
types of vertices changed, also when the diagram has wens already. -/
theorem cong_wenAtEnds_wenjugate {d : Diagram Bool} (hd : d.Valid) :
    Cong WRel u d.wenAtEnds (wenjugate d) := by
  -- wens at all ends, by the relations TV and CW
  have hall : twist (potOf true (List.range d.vertices.length) (List.range d.caps)) d =
      twist (fun _ => true) d := by
    refine twist_congr hd fun ε hε => ?_
    induction ε using End.cases' with
    | tangle i => rfl
    | leg v l =>
      rw [potOf_leg]
      simpa using lt_of_leg_mem_skeletonEnds hε
    | cap k =>
      rw [potOf_cap]
      simpa using lt_of_cap_mem_skeletonEnds hε
  have hchain := reflTransGen_twist_potOf hd true (List.range d.caps) List.nodup_range
    (fun k hk => List.mem_range.1 hk) (List.range d.vertices.length) List.nodup_range
    (fun v hv' => List.mem_range.1 hv')
  rw [hall, ← wenAtEnds_eq_twist] at hchain
  have h1 : Cong WRel u (twist (fun _ => true) d) d.wenAtEnds :=
    Cong.of_eqvGen <| Relation.EqvGen.mono (fun _ _ h => WenRel.wRel h) _ _
      (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hchain)
  -- wens after the marks of the closed components, and then around them
  have hT : (twist (fun _ => true) d).Valid := hd.twist _
  have hf : ∀ w : List Mark, (w.flatMap fun x => [x, Mark.wen, Mark.wen]).filter
      (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen := fun w => by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.flatMap_cons, List.filter_append, ih]
      by_cases hx : x = Mark.wen <;> simp [hx]
  have hA := hT.setLoops_map hf
  have hB := hT.setLoops_map filter_flatMap_wrapMark
  have h2 : Cong WRel u (twist (fun _ => true) d) ((twist (fun _ => true) d).setLoops
      ((twist (fun _ => true) d).loops.map fun w =>
        w.flatMap fun x => [x, Mark.wen, Mark.wen])) := by
    refine cong_of_cancelWens_eq hT hA (ext_of rfl rfl rfl rfl ?_ rfl)
    change List.map _ _ = List.map _ (List.map _ _)
    rw [List.map_map]
    refine List.map_congr_left fun w _ => ?_
    have h := cancelWens_flatMap_pairs [] w
    rw [List.append_nil, List.append_nil] at h
    exact h.symm
  have h3 := Cong.of WRel u (Or.inl ⟨hA, hB, Or.inl (same_setLoops_map (twist (fun _ => true) d)
    (twist (fun _ => true) d).loops fun w => Cycle.coe_eq_coe.2 (isRotated_flatMap_wrapMark w))⟩)
  -- wens around the marks of the edges
  have hv := (valid_setVertices d (d.vertices.map not) (List.length_map _)).2 hd
  have h4 : Cong WRel u ((twist (fun _ => true) d).setLoops
      ((twist (fun _ => true) d).loops.map fun w => w.flatMap wrapMark))
      ((d.setVertices (d.vertices.map not)).reword (fun w => w.flatMap wrapMark) d.chords) := by
    refine cong_of_cancelWens_eq hB (hv.mapWords fun w => .of_eq (filter_flatMap_wrapMark w))
      (ext_of rfl ?_ rfl ?_ rfl rfl)
    · change twistTypes (fun _ => true) d.vertices = d.vertices.map not
      refine List.ext_getElem (by rw [length_twistTypes, List.length_map]) fun i h1 h2 => ?_
      rw [length_twistTypes] at h1
      rw [getElem_twistTypes _ _ h1, List.getElem_map, Bool.bne_true]
    · change List.map _ (List.map _ d.strands) = List.map _ (List.map _ d.strands)
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun s _ =>
        Prod.ext rfl (Prod.ext (cancelWens_flatMap_wrapMark s.2.1).symm rfl)
  exact Cong.trans _ _ (Cong.symm _ _ h1) (Cong.trans _ _ h2 (Cong.trans _ _ h3
    (Cong.trans _ _ h4 (cong_wrapMark hv))))

/-- **A wen at every tangle end respects the congruence of w-tangled foams.** -/
theorem Cong.wenAtEnds {a b : Diagram Bool} (h : Cong WRel foamAux a b) :
    Cong WRel foamAux a.wenAtEnds b.wenAtEnds := by
  rcases Cong.eq_or_valid (fun _ _ => valid_of_wRel) h with rfl | ⟨ha, hb⟩
  · exact Cong.refl _ _ _
  · exact Cong.trans _ _ (cong_wenAtEnds_wenjugate ha)
      (Cong.trans _ _ h.wenjugate (Cong.symm _ _ (cong_wenAtEnds_wenjugate hb)))

/-- **A wen at every tangle end respects the congruence of the skeleta** of w-tangled foams. -/
theorem Cong.wenAtEnds_forget {a b : Diagram Bool}
    (h : Cong (fun d d' => WRel d d' ∨ Forget d d') foamAux a b) :
    Cong (fun d d' => WRel d d' ∨ Forget d d') foamAux a.wenAtEnds b.wenAtEnds := by
  have hM : ∀ a b : Diagram Bool, WRel a b ∨ Forget a b → a.Valid ∧ b.Valid := fun a b h =>
    h.elim valid_of_wRel fun h => ⟨h.1, by
      rw [h.2]
      exact h.1.skeleton⟩
  have hw : ∀ {d : Diagram Bool}, d.Valid →
      Cong (fun d d' => WRel d d' ∨ Forget d d') foamAux d.wenAtEnds (WFoamB.wenjugate d) :=
    fun hd =>
    Cong.mono _ _ (fun _ _ => Or.inl) (cong_wenAtEnds_wenjugate hd)
  rcases Cong.eq_or_valid hM h with rfl | ⟨ha, hb⟩
  · exact Cong.refl _ _ _
  · exact Cong.trans _ _ (hw ha) (Cong.trans _ _
      (h.wenjugate_of (M := fun d d' => WRel d d' ∨ Forget d d')
        fun _ _ h => h.imp WRel.wenjugate Forget.wenjugate) (Cong.symm _ _ (hw hb)))

end WFoamB
