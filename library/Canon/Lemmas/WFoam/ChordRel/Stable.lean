import Canon.Lemmas.WFoam.ChordRel.Binary
import Canon.Lemmas.WFoam.ChordRel.Unzip

/-!
# The operations on chord diagrams

The operations of signed knotted trivalent graphs send the relations of chord diagrams to
relations (`WFoamB.ChordRel.le_comap_unaryLin`, `WFoamB.ChordRel.le_comap_binaryLin`). Their
terms are chord diagrams, an operation with one input keeps the number of chords and one with
two inputs adds the numbers of chords, and the skeleton of a chord diagram is a chord diagram
of its shape.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp ChordSpace

variable {K : Type*} [Field K]

/-! ### The relations are kept -/

/-- The operations with one input respect the relations. -/
theorem respects_chordUnary (i : Op₁) :
    Respects K fun d => evalTerms K (cls K) (chordUnary i d) := by
  rcases i with (ε | k) | ε
  · exact respects_chordSwitch ε
  · exact respects_chordSwitchLoop k
  · exact respects_chordUnzip ε

/-- An operation with one input sends relations to relations. -/
theorem le_comap_unaryLin (i : Op₁) :
    WFoamB.ChordRel K ≤ (WFoamB.ChordRel K).comap (unaryLin K i) :=
  le_comap_of_respects (chordUnary i) (respects_chordUnary i)

/-- An operation with two inputs sends relations in the second input to relations. -/
theorem le_comap_binaryLin (j : Op₂) (x : Diag →₀ K) :
    WFoamB.ChordRel K ≤ (WFoamB.ChordRel K).comap (binaryLin K j x) := by
  intro y hy
  rw [Submodule.mem_comap]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hf hg
  | single a r =>
    have h := le_comap_of_respects (fun b => chordBinary j a.1 b)
      (respects_chordBinary_right (K := K) j a.2) hy
    have e : binaryLin K j (Finsupp.single a r) y =
        r • Finsupp.linearCombination K (fun b : Diag => chordSum K (chordBinary j a.1 b.1)) y := by
      unfold binaryLin
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply]
    rw [e]
    exact Submodule.smul_mem _ r h

/-- An operation with two inputs sends relations in the first input to relations. -/
theorem le_comap_binaryLin_flip (j : Op₂) (y : Diag →₀ K) :
    WFoamB.ChordRel K ≤ (WFoamB.ChordRel K).comap ((binaryLin K j).flip y) := by
  intro x hx
  rw [Submodule.mem_comap, LinearMap.flip_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | single b r =>
    have h := le_comap_of_respects (fun a => chordBinary j a b.1)
      (respects_chordBinary_left (K := K) j b.2) hx
    have e : ∀ z : Diag →₀ K, binaryLin K j z (Finsupp.single b r) =
        r • Finsupp.linearCombination K (fun a : Diag => chordSum K (chordBinary j a.1 b.1)) z := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, map_add, smul_add]
      | single a s =>
        unfold binaryLin
        rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
          Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_comm]
    rw [e]
    exact Submodule.smul_mem _ r h

/-! ### The terms -/

/-- The switch keeps the number of vertices. -/
theorem length_flipAt (e : End) (vs : List Bool) : (SKTG.flipAt e vs).length = vs.length := by
  rcases e with i | ⟨v, l⟩ | c <;> simp only [SKTG.flipAt]
  split_ifs <;> simp

/-- A chord diagram with an edge switched is a chord diagram. -/
theorem isChordDiagram_switchWith {d : Diagram Unit} (hd : IsChordDiagram d) (ε : End) :
    IsChordDiagram (switchWith id ε d) := by
  unfold switchWith
  split
  · exact hd
  · refine (hd.switch ε).setVertices ?_
    rw [length_flipAt, length_flipAt, vertices_switch (HasSkeleton.nodup_strandEnds hd.1.1)]

/-- A chord diagram with a closed component switched is a chord diagram. -/
theorem isChordDiagram_switchLoop {d : Diagram Unit} (hd : IsChordDiagram d) (k : ℕ) :
    IsChordDiagram (switchLoop id k d) := by
  cases hw : d.loops[k]? with
  | none =>
    unfold switchLoop
    rw [hw]
    exact hd
  | some w =>
    rw [switchLoop_eq hw]
    exact (hd.reverseLoop hw).1

/-- The terms of an operation with one input on a chord diagram are chord diagrams. -/
theorem isChordDiagram_of_mem_chordUnary (i : Op₁) {d : Diagram Unit} (hd : IsChordDiagram d)
    {t : ℤ × Diagram Unit} (ht : t ∈ chordUnary i d) : IsChordDiagram t.2 := by
  rcases i with (ε | k) | ε
  · change t ∈ chordSwitch ε d at ht
    unfold chordSwitch at ht
    split at ht <;> rw [List.mem_singleton] at ht <;> subst ht
    · exact hd
    · exact isChordDiagram_switchWith hd ε
  · change t ∈ chordSwitchLoop k d at ht
    unfold chordSwitchLoop at ht
    split at ht <;> rw [List.mem_singleton] at ht <;> subst ht
    · exact hd
    · exact isChordDiagram_switchLoop hd k
  · exact isChordDiagram_of_mem_chordUnzip hd ε ht

/-- The number of chords of a diagram with an edge switched. -/
theorem length_chords_switchWith (ε : End) (d : Diagram Unit) :
    (switchWith id ε d).chords.length = d.chords.length := by
  unfold switchWith
  split
  · rfl
  · exact congrArg List.length (chords_switch d ε)

/-- The number of chords of a diagram with a closed component switched. -/
theorem length_chords_switchLoop (k : ℕ) (d : Diagram Unit) :
    (switchLoop id k d).chords.length = d.chords.length := by
  unfold switchLoop
  cases d.loops[k]? with
  | none => rfl
  | some w =>
    show (d.chords.zipIdx.map _).length = _
    rw [List.length_map, List.length_zipIdx]

/-- The chords of an unzipped diagram. -/
theorem chords_unzipWith (v v' : ℕ) (a b : List Mark) (d : Diagram Unit) :
    (unzipWith v v' a b d).chords = d.chords := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    unfold unzipWith
    rw [hs]
  | some s =>
    rw [unzipWith_eq (by rw [hs]; rfl), Closing.chords_finish]
    exact chords_edgeRest v d

/-- The terms of an operation with one input have the chords of the diagram. -/
theorem length_chords_of_mem_chordUnary (i : Op₁) (d : Diagram Unit)
    {t : ℤ × Diagram Unit} (ht : t ∈ chordUnary i d) : t.2.chords.length = d.chords.length := by
  have hfrom : ∀ v, t ∈ chordUnzipFrom v d → t.2.chords.length = d.chords.length := by
    intro v h
    unfold chordUnzipFrom at h
    split at h
    · split_ifs at h
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
        rw [chords_unzipWith]
      · rw [List.mem_singleton.1 h]
    · rw [List.mem_singleton.1 h]
  rcases i with (ε | k) | ε
  · change t ∈ chordSwitch ε d at ht
    unfold chordSwitch at ht
    split at ht <;> rw [List.mem_singleton] at ht <;> subst ht
    · rfl
    · exact length_chords_switchWith ε d
  · change t ∈ chordSwitchLoop k d at ht
    unfold chordSwitchLoop at ht
    split at ht <;> rw [List.mem_singleton] at ht <;> subst ht
    · rfl
    · exact length_chords_switchLoop k d
  · change t ∈ chordUnzip ε d at ht
    unfold chordUnzip at ht
    split at ht
    · split_ifs at ht
      · split at ht
        · exact hfrom _ ht
        · split_ifs at ht
          · exact hfrom _ ht
          · rw [List.mem_singleton.1 ht]
        · rw [List.mem_singleton.1 ht]
      · rw [List.mem_singleton.1 ht]
    · rw [List.mem_singleton.1 ht]

/-- An operation with two inputs adds the numbers of chords. -/
theorem length_chords_glue (j : Op₂) {a b : Diagram Unit} (ha : IsChordDiagram a)
    (h : Fits j a b) : (glue j a b).chords.length = a.chords.length + b.chords.length := by
  have hj : ∀ A : Diagram Unit, A.chords = a.chords →
      (juxt A b).chords.length = a.chords.length + b.chords.length := fun A hA => by
    rw [chords_juxt, hA, List.length_append]
  rcases j with (ε | k) | _ | ⟨ε | k, sg⟩
  · show (SKTG.insert ε a b).chords.length = _
    rw [insert_eq h.1 h.2, Closing.chords_finish, hj _ (isCut_cutEdge h.1 _ _).chords]
  · show (insertLoop k a b).chords.length = _
    rw [insertLoop_eq h.1 h.2, Closing.chords_finish, hj _ (isCut_cutLoop h.1 _ _).chords]
  · show (SKTG.union a b).chords.length = _
    rw [union_eq h.1 h.2, Closing.chords_finish, hj _ rfl]
  · show (SKTG.stick ε sg a b).chords.length = _
    rw [stick_eq ha.1.1 h.1 h.2, Closing.chords_finish, hj _ (isCut_cutEdge h.1 _ _).chords]
  · show (stickLoop k sg a b).chords.length = _
    rw [stickLoop_eq h.1 h.2, Closing.chords_finish, hj _ (isCut_cutLoop h.1 _ _).chords]

/-! ### The skeleta -/

/-- A chord diagram has the shape of its skeleton. -/
theorem sameShape_skeleton (d : Diagram Unit) : SameShape d (d.skeleton : Diagram Unit) := by
  refine ⟨rfl, rfl, List.Perm.of_eq ?_, ?_⟩
  · simp [Diagram.skeleton, Function.comp_def]
  · simp [Diagram.skeleton]

/-- The skeleton of a chord diagram is a chord diagram without chords. -/
theorem isChordDiagram_skeleton {d : Diagram Unit} (hd : IsChordDiagram d) :
    IsChordDiagram (d.skeleton : Diagram Unit) := by
  refine ⟨hd.1.skeleton, hd.2.1, fun h => hd.2.2.1 ?_, hd.2.2.2⟩
  rcases Diagram.mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact Diagram.mem_marks.2 (Or.inl ⟨t, ht, (List.mem_filter.1 hx).1⟩)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact Diagram.mem_marks.2 (Or.inr ⟨u, hu, (List.mem_filter.1 hx).1⟩)

/-- An operation with two inputs fits the skeleta when it fits the diagrams. -/
theorem fits_skeleton (j : Op₂) {a b : Diagram Unit} :
    Fits j (a.skeleton : Diagram Unit) b.skeleton ↔ Fits j a b :=
  fits_congr j (sameShape_skeleton a) (sameShape_skeleton b)

end WFoamB.ChordRel
