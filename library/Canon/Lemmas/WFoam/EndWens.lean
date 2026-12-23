import Canon.Lemmas.WFoam.WenCancel
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.ArrowCoproductRel
import Canon.Lemmas.WFoam.Symbol.KeptOps

/-!
# A wen at every tangle end, on foams and on arrow diagrams

Definition 4.20 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*,
wenjugates a foam without wens by a wen at every tangle end. In the space of arrow diagrams on
skeleta with wens the same composition multiplies a diagram by `-1` for every arrow tail, the
tails on closed components included (`WFoamB.ArrowSpace.of_twist_ends`), which is how Section
4.6 of the source describes wenjugation there. The proof carries the chain of wen moves for
foams over to arrow diagrams by the map that forgets the signs of the crossings and multiplies
by `-1` for every negative one. Diagrams of orientable foams carry no wens
(`WFoamB.Generated.wenFree_of_orientable`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The arrow diagram of a foam diagram, every crossing an arrow, with the sign `-1` for
every negative crossing. -/
noncomputable def signedArrows (e : Diagram Bool) : Raw K false :=
  ((-1 : K) ^ e.chords.count false) • of K false (e.mapChords fun _ => ())

/-- Changing one sign changes the parity of the number of negative signs. -/
theorem neg_one_pow_count_modify : ∀ (l : List Bool) (c : ℕ), c < l.length →
    (-1 : K) ^ (l.modify c not).count false = -((-1 : K) ^ l.count false)
  | [], c, h => absurd h (Nat.not_lt_zero c)
  | a :: l, 0, _ => by cases a <;> simp [pow_succ]
  | a :: l, c + 1, h => by
    have ih := neg_one_pow_count_modify l c (Nat.lt_of_succ_lt_succ h)
    cases a <;> simp [pow_succ, ih]

/-- A chord attribute change keeps a diagram valid. -/
theorem valid_mapChords_unit {e : Diagram Bool} (he : e.Valid) :
    (e.mapChords fun _ => ()).Valid := by
  refine ⟨he.1, ?_⟩
  have h : (e.mapChords fun _ => ()).chords.length = e.chords.length := List.length_map _
  rw [h]
  exact he.2

/-- The arrows of a diagram do not see the change of a sign. -/
theorem mapChords_modifyChord (e : Diagram Bool) (c : ℕ) :
    (e.modifyChord not c).mapChords (fun _ => ()) = e.mapChords fun _ => () :=
  Diagram.ext_of rfl rfl rfl rfl rfl (by
    change (e.chords.modify c not).map (fun _ => ()) = e.chords.map fun _ => ()
    simp [List.map_const', List.length_modify])

/-- A move of wens does not change the signed arrows of a foam diagram. -/
theorem signedArrows_eq_of_wenMoveRel {a b : Diagram Bool} (h : WenMoveRel a b) :
    signedArrows K a = signedArrows K b := by
  rcases h with ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
  · have hA := valid_mapChords_unit ha
    have hB := valid_mapChords_unit hb
    have hlen : (a.mapChords fun _ => ()).chords.length = a.chords.length := List.length_map _
    have hkeep : b.chords = a.chords →
        (b.mapChords fun _ => ()) ∈ ArrowRel.wenMoves (a.mapChords fun _ => ()) →
        signedArrows K a = signedArrows K b := by
      intro hc hm
      unfold signedArrows
      rw [hc, of_eq_of_mem_wenMoves K hA hB hm]
    rcases h with ⟨c, hc, rfl | ⟨hbef, rfl⟩⟩ | h | ⟨k, hk, hn, rfl⟩ | ⟨v, hv, h0, h1, h2, rfl⟩
    · refine hkeep rfl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨c, ?_, rfl⟩))))
      rw [hlen]
      exact hc
    · have hm : (((a.mapWords (swapAdj Mark.wen (Mark.over c))).modifyChord not c).mapChords
          fun _ => ()) ∈ ArrowRel.wenTailMoves (a.mapChords fun _ => ()) := by
        rw [mapChords_modifyChord]
        refine List.mem_filterMap.2 ⟨c, ?_, if_pos hbef⟩
        rw [hlen]
        exact hc
      unfold signedArrows
      have hcount := neg_one_pow_count_modify K a.chords c (List.mem_range.1 hc)
      change _ = ((-1 : K) ^ (a.chords.modify c not).count false) • _
      rw [hcount, eq_neg_of_add_eq_zero_left (of_add_of_mem_wenTailMoves K hA hm),
        smul_neg, neg_smul]
    · obtain rfl := h
      exact hkeep rfl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton.2 rfl))))
    · exact hkeep rfl (List.mem_append_left _ (List.mem_append_right _
        (List.mem_filterMap.2 ⟨k, hk, if_pos hn⟩)))
    · refine hkeep rfl (List.mem_append_right _
        (List.mem_filterMap.2 ⟨v, hv, if_pos ⟨h0, h1, h2⟩⟩))
  · have hc : b.chords = a.chords := h.2.2.2.1
    unfold signedArrows
    rw [hc, of_eq_of_same K false (valid_mapChords_unit ha) (valid_mapChords_unit hb)
      ⟨h.1, h.2.1, h.2.2.1, congrArg (List.map fun _ => ()) hc, h.2.2.2.2.1, h.2.2.2.2.2⟩]

/-- In the space of arrow diagrams on skeleta with wens, a diagram without wens composed with
a wen at every tangle end is the diagram with all vertex types changed, multiplied by `-1` for
every arrow, that is for every arrow tail. -/
theorem of_twist_ends {D : Diagram Unit} (hD : D.Valid) (hw : Mark.wen ∉ D.marks) :
    of K false (twist (potOf true [] []) D) =
      ((-1 : K) ^ D.chords.length) • of K false (D.setVertices (D.vertices.map not)) := by
  have hU : ∀ (l : List Unit) (s : Bool), (l.map fun _ => s).map (fun _ => ()) = l :=
    fun l s => by rw [List.map_map]; exact List.map_id l
  have he : (D.mapChords fun _ => true).Valid := by
    refine ⟨hD.1, ?_⟩
    have h : (D.mapChords fun _ => true).chords.length = D.chords.length := List.length_map _
    rw [h]
    exact hD.2
  have hinv : ∀ a b, Relation.EqvGen WenMoveRel a b → signedArrows K a = signedArrows K b := by
    intro a b h
    induction h with
    | rel _ _ h => exact signedArrows_eq_of_wenMoveRel K h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have h := hinv _ _ (wenMoveRel_twist_wenjugate he hw)
  have hl : (twist (potOf true [] []) (D.mapChords fun _ => true)).mapChords (fun _ => ()) =
      twist (potOf true [] []) D :=
    Diagram.ext_of rfl rfl rfl rfl rfl (hU D.chords true)
  have hr : (wenjugate (D.mapChords fun _ => true)).mapChords (fun _ => ()) =
      D.setVertices (D.vertices.map not) :=
    Diagram.ext_of rfl rfl rfl rfl rfl (by
      change ((D.chords.map fun _ => true).map not).map (fun _ => ()) = D.chords
      rw [List.map_map, List.map_map]
      exact List.map_id D.chords)
  have hcl : (twist (potOf true [] []) (D.mapChords fun _ => true)).chords.count false = 0 := by
    change (D.chords.map fun _ => true).count false = 0
    exact List.count_eq_zero.2 fun h => by simp at h
  have hcr : (wenjugate (D.mapChords fun _ => true)).chords.count false = D.chords.length := by
    change ((D.chords.map fun _ => true).map not).count false = D.chords.length
    simp [List.map_const']
  simp only [signedArrows, hl, hr, hcl, hcr, pow_zero, one_smul] at h
  exact h

end ArrowSpace

/-! ### Diagrams of orientable foams carry no wens -/

/-- **A diagram of an orientable w-tangled foam carries no wens.** -/
theorem Generated.wenFree_of_orientable {d : Diagram Bool}
    (h : Generated (fun g => foamGen (Sum.inl g)) ofoamAux d) : Mark.wen ∉ d.marks := by
  have hp : ∀ a : Diagram Bool, a.WenFree → a.proper.WenFree := by
    intro a ha
    unfold proper
    split_ifs
    · exact ha
    · decide
  refine h (fun d => d.WenFree) ?_ (by decide) ?_ ?_ ?_
  · unfold WenFree
    decide
  · intro a b ha hb
    exact (wenFree_juxt _ _).2 ⟨hp a ha, hp b hb⟩
  · intro ins out D a ha
    unfold properOp
    split_ifs
    · exact (wenFree_rewire D _).2 (hp a ha)
    · exact hp a ha
  · intro i a ha
    unfold properOp
    split_ifs
    · exact wenFree_ofoamAux (hp a ha) i
    · exact hp a ha

end WFoamB
