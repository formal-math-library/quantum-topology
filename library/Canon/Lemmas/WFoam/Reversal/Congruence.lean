import Canon.Lemmas.WFoam.Reversal.Operations

/-!
# The congruence of w-tangled foams and the reversal of all edges

When two foam diagrams are congruent, so are the diagrams with every edge and every closed
component reversed (`WFoamB.Cong.reverseAll`); the same holds for the congruence of their
skeleta (`WFoamB.Cong.reverseAll_forget`).
-/

namespace WFoamB

open WFoamB.Diagram

variable {M : Diagram Bool → Diagram Bool → Prop}

/-- Reversing everything keeps the edges with the parities of their wens. -/
theorem parityEq_reverseAll {a b : Diagram Bool} (h : ParityEq a b) :
    ParityEq a.reverseAll b.reverseAll := by
  have key : ∀ d : Diagram Bool, d.reverseAll.edgeParities =
      d.edgeParities.map fun p => (p.2.2, p.2.1, p.1) := fun d => by
    unfold edgeParities edgeParitiesOf
    rw [strands_reverseAll, List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    change (s.2.2, edgeParity _ s.2.2 (wenCount s.2.1.reverse) s.1, s.1) = _
    rw [edgeParity_comm, wenCount, List.count_reverse]
    rfl
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [key, key]
  exact h.2.2.2.map _

/-- The operations that create no cap, made on a diagram and then reversed. -/
theorem Cong.reverseAll_edgeAux (hM : IsMoves M) {a b : Diagram Bool} (ha : a.Valid)
    (hb : b.Valid) (hp : ParityEq a b) (h : Cong M foamAux a.reverseAll b.reverseAll)
    (i : (End ⊕ ℕ ⊕ End) ⊕ {_u : Unit // false = true}) :
    Cong M foamAux (edgeAux false i a).reverseAll (edgeAux false i b).reverseAll := by
  have har := (valid_reverseAll a).2 ha
  have hbr := (valid_reverseAll b).2 hb
  have go : ∀ j, Cong M foamAux (edgeAux false (Sum.inl j) a.reverseAll)
      (edgeAux false (Sum.inl j) b.reverseAll) :=
    cong_edgeAux_inl id (fun _ _ => rfl) har hbr (parityEq_reverseAll hp) h
  rcases i with (ε | v | ε) | u
  · change Cong M foamAux (switchEdge ε a).reverseAll (switchEdge ε b).reverseAll
    rw [reverseAll_switchEdge, reverseAll_switchEdge]
    exact go (Sum.inl ε)
  · change Cong M foamAux (edgeUnzipFrom v a).reverseAll (edgeUnzipFrom v b).reverseAll
    by_cases hu : ∃ v', EdgeUnzippable v v' a
    · obtain ⟨v', hu⟩ := hu
      have key : ∀ {x : Diagram Bool}, x.Valid → EdgeUnzippable v v' x →
          Cong M foamAux (edgeUnzipFrom v x).reverseAll (edgeUnzipFrom v' x.reverseAll) :=
        fun hx hux => Cong.of _ _ (hM.ofORel _ _ ⟨(valid_reverseAll _).2 (valid_edgeUnzipFrom hx v),
          valid_edgeUnzipFrom ((valid_reverseAll _).2 hx) v',
          Or.inl (same_reverseAll_edgeUnzipFrom hx hux)⟩)
      exact Cong.trans _ _ (key ha hu) (Cong.trans _ _ (go (Sum.inr (Sum.inl v')))
        (Cong.symm _ _ (key hb ((hp.edgeUnzippable_iff ha.1 hb.1 v v').1 hu))))
    · rw [edgeUnzipFrom_of_not fun v' h' => hu ⟨v', h'⟩, edgeUnzipFrom_of_not fun v' h' =>
        hu ⟨v', (hp.edgeUnzippable_iff ha.1 hb.1 v v').2 h'⟩]
      exact h
  · change Cong M foamAux (Diagram.delete ε a).reverseAll (Diagram.delete ε b).reverseAll
    rw [reverseAll_delete, reverseAll_delete]
    exact go (Sum.inr (Sum.inr ε))
  · exact absurd u.2 Bool.false_ne_true

/-- **The reversal of all edges and closed components respects the congruence** of foams, when it
carries the relations to congruences. -/
theorem Cong.reverseAll_of (hM : IsMoves M) (hS : SplitSteps M false)
    (hR : ∀ a b, M a b → Cong M foamAux a.reverseAll b.reverseAll) {a b : Diagram Bool}
    (h : Cong M foamAux a b) : Cong M foamAux a.reverseAll b.reverseAll := by
  let r : Diagram Bool → Diagram Bool → Prop := fun a b =>
    a = b ∨ (a.Valid ∧ b.Valid ∧ ParityEq a b ∧ Cong M foamAux a.reverseAll b.reverseAll)
  have hpr : ∀ {a b : Diagram Bool}, r a b → a.proper.Valid ∧ b.proper.Valid ∧
      ParityEq a.proper b.proper ∧ Cong M foamAux a.proper.reverseAll b.proper.reverseAll := by
    rintro a b (rfl | h)
    · exact ⟨valid_proper a, valid_proper a, .refl _, Cong.refl _ _ _⟩
    · rw [proper_of_valid h.1, proper_of_valid h.2.1]
      exact h
  have key : r a b := by
    refine (cong_foamAux_iff hM hS).1 h r ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      (fun a b hab => Or.inr ⟨(hM.valid a b hab).1, (hM.valid a b hab).2.1,
        (hM.valid a b hab).2.2, hR a b hab⟩) ?_ ?_ ?_
    · rintro a b (rfl | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1, h3.symm, h4.symm M foamAux⟩
    · rintro a b c (rfl | h) (rfl | h')
      · exact Or.inl rfl
      · exact Or.inr h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans M foamAux h'.2.2.2⟩
    · intro a a' b b' h h'
      obtain ⟨va, va', p, c⟩ := hpr h
      obtain ⟨vb, vb', p', c'⟩ := hpr h'
      refine Or.inr ⟨va.juxt vb, va'.juxt vb', p.juxt va.1 va'.1 p', ?_⟩
      change Cong M foamAux (Diagram.juxt a.proper b.proper).reverseAll
        (Diagram.juxt a'.proper b'.proper).reverseAll
      rw [reverseAll_juxt, reverseAll_juxt]
      exact Cong.juxt_of_valid ((valid_reverseAll _).2 va) ((valid_reverseAll _).2 va')
        ((valid_reverseAll _).2 vb) ((valid_reverseAll _).2 vb') c c'
    · intro ins out D a b h
      obtain ⟨va, vb, p, c⟩ := hpr h
      refine Or.inr ?_
      unfold properOp
      rw [if_pos (va.rewire D), if_pos (vb.rewire D)]
      refine ⟨va.rewire D, vb.rewire D, p.rewire D va vb, ?_⟩
      have hD : ∀ {x : Diagram Bool}, x.Valid → Cong M foamAux (Diagram.rewire D x).reverseAll
          (Diagram.rewire D.reverse x.reverseAll) := fun hx =>
        Cong.of _ _ (hM.ofORel _ _ ⟨(valid_reverseAll _).2 (hx.rewire D),
          ((valid_reverseAll _).2 hx).rewire _, Or.inl (strandPerm_reverseAll_rewire hx D).same⟩)
      have var := (valid_reverseAll _).2 va
      have vbr := (valid_reverseAll _).2 vb
      exact Cong.trans _ _ (hD va) (Cong.trans _ _ (Cong.rewire_of_valid D.reverse var vbr
        (var.rewire _) (vbr.rewire _) c) (Cong.symm _ _ (hD vb)))
    · intro i a b h
      obtain ⟨va, vb, p, c⟩ := hpr h
      refine Or.inr ?_
      unfold properOp
      rw [if_pos (valid_edgeAux va i), if_pos (valid_edgeAux vb i)]
      exact ⟨valid_edgeAux va i, valid_edgeAux vb i, parityEq_edgeAux va vb p i,
        Cong.reverseAll_edgeAux hM va vb p c i⟩
  rcases key with rfl | h
  · exact Cong.refl _ _ _
  · exact h.2.2.2

/-- **The reversal of all edges and closed components respects the congruence of w-tangled
foams.** -/
theorem Cong.reverseAll {a b : Diagram Bool} (h : Cong WRel foamAux a b) :
    Cong WRel foamAux a.reverseAll b.reverseAll :=
  Cong.reverseAll_of isMoves_wRel splitSteps_wRel (fun _ _ h => h.cong_reverseAll) h

/-- The reversed diagram has the reversed skeleton. -/
theorem skeleton_reverseAll (d : Diagram Bool) :
    (d.reverseAll.skeleton : Diagram Bool) = (d.skeleton : Diagram Bool).reverseAll := by
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · change (d.strands.map revStrand).map _ = (d.strands.map _).map revStrand
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => by simp [revStrand, List.filter_reverse]
  · change (d.loops.map List.reverse).map _ = (d.loops.map _).map List.reverse
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => by simp [List.filter_reverse]

/-- **The reversal of all edges and closed components respects the congruence of the skeleta** of
w-tangled foams. -/
theorem Cong.reverseAll_forget {a b : Diagram Bool}
    (h : Cong (fun d d' => WRel d d' ∨ Forget d d') foamAux a b) :
    Cong (fun d d' => WRel d d' ∨ Forget d d') foamAux a.reverseAll b.reverseAll := by
  refine Cong.reverseAll_of isMoves_wRel.forget splitSteps_wRel_forget ?_ h
  rintro a b (h | ⟨ha, rfl⟩)
  · exact Cong.mono _ _ (fun _ _ h => Or.inl h) h.cong_reverseAll
  · exact Cong.of _ _ (Or.inr ⟨(valid_reverseAll a).2 ha, (skeleton_reverseAll a).symm⟩)

end WFoamB
