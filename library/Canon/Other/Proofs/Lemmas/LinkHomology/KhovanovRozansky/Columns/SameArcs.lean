import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Replacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.NamedReplacement

/-!
# Matching the arcs that pass a piece

Two marked codes on one boundary have in common the arcs that join the same two boundary points.
Matching just these leaves every crossing and mark inside, and the boundary distinct. In the
least marking of a code without circles the arcs are exactly the edges from end to end.

## Main definitions

* `MarkingMatching.sameArcs`.

## Main results

* `MarkingMatching.sameArcs_arcs_eq_none_iff`, `Marking.exists_minimal_endArcs`;
* `MarkingMatching.natCard_unmatched_sameArcs`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

namespace Marking

variable (ν : Marking D)

/-- The arc from a boundary point is one. -/
lemma eq_of_tail_eq_end {j j' : Fin ν.arcs.length} {i : Fin b}
    (h : (ν.arcs.get j).2 = C (X i)) (h' : (ν.arcs.get j').2 = C (X i)) : j = j' := by
  obtain ⟨item, hinj, hitem⟩ := ν.exists_arcItem
  have key : ∀ k, (ν.arcs.get k).2 = C (X i) →
      ∃ x : DiagramEdge D, item k = .inl x ∧ x.1 = .inr i := by
    intro k hk
    have ht := (hitem k).2
    rw [hk] at ht
    rcases hz : item k with x | m <;> rw [hz] at ht
    · refine ⟨x, rfl, ?_⟩
      rcases hy : x.1 with y | o
      · simp [itemTail, endPoint, hy] at ht
      · simp [itemTail, endPoint, hy, X_injective.eq_iff] at ht
        rw [ht]
    · exact absurd (List.singleton_injective ht) fun h => by
        simpa [coeff_X, coeff_C, eq_comm] using congrArg (coeff (Finsupp.single m 1)) h
  obtain ⟨x, hx, hxi⟩ := key j h
  obtain ⟨x', hx', hxi'⟩ := key j' h'
  exact hinj (hx.trans ((congrArg Sum.inl (Subtype.ext (hxi.trans hxi'.symm))).trans hx'.symm))

variable (D) in
/-- Without circles the least marking has one arc for each edge from end to end, and no other. -/
theorem exists_minimal_endArcs (hf : D.numFreeCircles = 0) :
    ∃ e : {o : Fin b // isSource D (.inr o) = true ∧ (D.edge (.inr o)).isRight} ≃
        Fin (Marking.minimal D).arcs.length,
      ∀ o, ∃ o', D.edge (.inr o.1) = .inr o' ∧
        (Marking.minimal D).arcs.get (e o) = (C (X o'), C (X o.1)) := by
  let μ := Marking.minimal D
  obtain ⟨item, hinj, hitem⟩ := μ.exists_arcItem
  have hends : ∀ j, ∃ o : {o : Fin b // isSource D (.inr o) = true ∧ (D.edge (.inr o)).isRight},
      ∃ o', D.edge (.inr o.1) = .inr o' ∧ μ.arcs.get j = (C (X o'), C (X o.1)) := fun j => by
    obtain ⟨hh, ht⟩ := hitem j
    rcases hz : item j with x | ⟨x, k⟩ | ⟨f, -⟩
    · rw [hz] at hh ht
      rcases hy : x.1 with y | o
      · simp [itemTail, endPoint, hy] at ht
      simp [itemTail, endPoint, hy] at ht
      rcases hy' : D.edge x.1 with y' | o'
      · exfalso
        have hm : μ.edgeMarks x = 0 := by simp [μ, Marking.minimal, onInnerEdges, hy]
        rw [show (Sum.inl x : μ.Item) = μ.stationEquiv.symm (.inl ⟨x, 0⟩) from rfl,
          itemHead_next_station, show (0 : Fin (μ.edgeMarks x + 1)) = Fin.last _ from
            Fin.ext (by simp [hm]), Fin.lastCases_last] at hh
        rw [hy'] at hh
        exact List.cons_ne_nil _ _ hh.symm
      have hs : isSource D (.inr o) = true := hy ▸ x.2
      have he : D.edge (.inr o) = .inr o' := hy ▸ hy'
      refine ⟨⟨o, hs, by rw [he]; rfl⟩, o', he, Prod.ext ?_ ht.symm⟩
      have hm : μ.edgeMarks x = 0 := by simp [μ, Marking.minimal, onInnerEdges, hy]
      rw [show (Sum.inl x : μ.Item) = μ.stationEquiv.symm (.inl ⟨x, 0⟩) from rfl,
        itemHead_next_station, show (0 : Fin (μ.edgeMarks x + 1)) = Fin.last _ from
          Fin.ext (by simp [hm]), Fin.lastCases_last] at hh
      rw [hy'] at hh
      exact (List.singleton_injective hh).symm
    · exfalso
      rw [hz] at hh
      have hk := k.pos
      have hx : x.1.isLeft = true ∧ (D.edge x.1).isLeft = true := by
        by_contra h
        have hm : μ.edgeMarks x = 0 := if_neg (by rwa [Bool.and_eq_true])
        omega
      obtain ⟨z, hz'⟩ := Sum.isLeft_iff.1 hx.2
      have hm : μ.edgeMarks x = 1 := by simp [μ, Marking.minimal, onInnerEdges, hx]
      rw [show (Sum.inr (Sum.inl ⟨x, k⟩) : μ.Item) = μ.stationEquiv.symm (.inl ⟨x, k.succ⟩)
        from rfl, itemHead_next_station, show k.succ = Fin.last _ from
          Fin.ext (show k.val + 1 = μ.edgeMarks x by have := k.isLt; omega),
        Fin.lastCases_last] at hh
      rw [hz'] at hh
      exact List.cons_ne_nil _ _ hh.symm
    · exact (Fin.cast hf f).elim0
  choose o o' ho hget using hends
  have hsurj : ∀ p : {o : Fin b // isSource D (.inr o) = true ∧ (D.edge (.inr o)).isRight},
      ∃ j, o j = p := by
    rintro ⟨p, hp, hp'⟩
    obtain ⟨q, hq⟩ := Sum.isRight_iff.1 hp'
    have hmem : (C (X q), C (X p)) ∈ μ.arcs := by
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨.inr p, hp⟩, mem_edgeList _, ?_⟩)
      have hpts : μ.edgePoints ⟨.inr p, hp⟩ = [C (X p), C (X q)] := by
        simp [edgePoints, endPoint, hq, μ, Marking.minimal, onInnerEdges]
        rfl
      show _ ∈ μ.edgeArcs _
      rw [edgeArcs, hpts]
      exact List.mem_singleton_self _
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine ⟨j, Subtype.ext ?_⟩
    exact (X_injective (C_injective _ _ ((congrArg Prod.snd hj).symm.trans
      (congrArg Prod.snd (hget j))))).symm
  let e := Equiv.ofBijective o ⟨fun j j' h => μ.eq_of_tail_eq_end
    (congrArg Prod.snd (hget j)) (by rw [h]; exact congrArg Prod.snd (hget j')), hsurj⟩
  refine ⟨e.symm, fun p => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective p
  rw [Equiv.symm_apply_apply]
  exact ⟨o' j, ho j, hget j⟩

end Marking

namespace MarkingMatching

variable (ν : Marking D) (ν' : Marking D')

/-- Two arcs join the same two boundary points, in the same direction. -/
def IsSameArc (j : Fin ν.arcs.length) (j' : Fin ν'.arcs.length) : Prop :=
  ∃ o o', ν.arcs.get j = (C (X o'), C (X o)) ∧ ν'.arcs.get j' = (C (X o'), C (X o))

variable {ν ν'}

lemma IsSameArc.eq_right {j : Fin ν.arcs.length} {j' k : Fin ν'.arcs.length}
    (h : IsSameArc ν ν' j j') (h' : IsSameArc ν ν' j k) : j' = k := by
  obtain ⟨o, o', e, f⟩ := h
  obtain ⟨p, p', e', f'⟩ := h'
  exact ν'.eq_of_tail_eq_end (congrArg Prod.snd f) ((congrArg Prod.snd f').trans
    (by rw [X_injective (C_injective _ _ (congrArg Prod.snd (e'.symm.trans e)))]))

lemma IsSameArc.eq_left {j k : Fin ν.arcs.length} {j' : Fin ν'.arcs.length}
    (h : IsSameArc ν ν' j j') (h' : IsSameArc ν ν' k j') : j = k := by
  obtain ⟨o, o', e, f⟩ := h
  obtain ⟨p, p', e', f'⟩ := h'
  exact ν.eq_of_tail_eq_end (congrArg Prod.snd e) ((congrArg Prod.snd e').trans
    (by rw [X_injective (C_injective _ _ (congrArg Prod.snd (f'.symm.trans f)))]))

variable (ν ν')

/-- The arcs of the same two boundary points are matched, all else is inside. -/
def sameArcs : MarkingMatching ν ν' where
  crossings := ⊥
  marks := ⊥
  arcs := pequivOfRelation (IsSameArc ν ν') (fun h h' => h.eq_right h') fun h h' => h.eq_left h'
  isPositive_eq _ _ h := by simp at h
  slot_eq _ _ h := by simp at h
  arc_eq j j' h := by
    obtain ⟨o, o', e, f⟩ := (mem_pequivOfRelation _ _).1 h
    exact ⟨.inr ⟨o', congrArg Prod.fst e, congrArg Prod.fst f⟩,
      .inr ⟨o, congrArg Prod.snd e, congrArg Prod.snd f⟩⟩

variable {ν ν'}

lemma mem_sameArcs_arcs {j : Fin ν.arcs.length} {j' : Fin ν'.arcs.length} :
    j' ∈ (sameArcs ν ν').arcs j ↔ IsSameArc ν ν' j j' := by
  exact mem_pequivOfRelation (R := IsSameArc ν ν') (fun h h' => h.eq_right h')
    fun h h' => h.eq_left h'

lemma sameArcs_arcs_eq_none_iff (j : Fin ν.arcs.length) :
    (sameArcs ν ν').arcs j = none ↔ ∀ j', ¬ IsSameArc ν ν' j j' := by
  rw [Option.eq_none_iff_forall_not_mem]
  exact forall_congr' fun j' => not_congr mem_sameArcs_arcs

lemma isSameArc_comm {j : Fin ν.arcs.length} {j' : Fin ν'.arcs.length} :
    IsSameArc ν ν' j j' ↔ IsSameArc ν' ν j' j :=
  ⟨fun ⟨o, o', e, f⟩ => ⟨o, o', f, e⟩, fun ⟨o, o', f, e⟩ => ⟨o, o', e, f⟩⟩

lemma sameArcs_arcs_symm_eq_none_iff (j : Fin ν'.arcs.length) :
    (sameArcs ν ν').arcs.symm j = none ↔ (sameArcs ν' ν).arcs j = none := by
  simp only [Option.eq_none_iff_forall_not_mem, PEquiv.mem_iff_mem, mem_sameArcs_arcs,
    isSameArc_comm (ν := ν) (ν' := ν')]

/-- Matching passing arcs leaves the boundary distinct. -/
theorem hasDistinctBoundary_sameArcs : (sameArcs ν ν').HasDistinctBoundary ∧
    (sameArcs ν ν').symm.HasDistinctBoundary := by
  refine ⟨fun e e' hm he => ?_, fun e e' hm he => ?_⟩
  all_goals
    let f : ∀ {T T' : VirtualTangleDiagram b} {μ : Marking T} {μ' : Marking T'}
        (M : MarkingMatching μ μ'),
        {y : Fin T.numCrossings × Fin 4 // M.crossings y.1 = none} ⊕
          {j : Fin μ.arcs.length // M.arcs j = none} × Bool →
        {y : Fin T.numCrossings × Fin 4 //
            (⊥ : MarkingMatching μ μ').crossings y.1 = none} ⊕
          {j : Fin μ.arcs.length // (⊥ : MarkingMatching μ μ').arcs j = none} × Bool :=
      fun M => Sum.map (fun y => ⟨y.1, rfl⟩) fun j => (⟨j.1.1, rfl⟩, j.2)
    have hinj : ∀ {T T' : VirtualTangleDiagram b} {μ : Marking T} {μ' : Marking T'}
        (M : MarkingMatching μ μ'), Function.Injective (f M) := fun M =>
      Sum.map_injective.2 ⟨fun y y' h => Subtype.ext (congrArg (·.1) h),
        fun j j' h => Prod.ext (Subtype.ext (congrArg (·.1.1) h)) (congrArg (·.2) h)⟩
    have hval : ∀ {T T' : VirtualTangleDiagram b} {μ : Marking T} {μ' : Marking T'}
        (M : MarkingMatching μ μ') u,
        (⊥ : MarkingMatching μ μ').innerEnd (f M u) = M.innerEnd u := by
      rintro T T' μ μ' M (y | ⟨j, v⟩) <;> rfl
    refine hinj _ (hasDistinctBoundary_bot _ _ ?_ ((hval _ _).trans (he.trans (hval _ _).symm)))
    rw [hval]
    rcases hm with ⟨m, m', h, -⟩ | h
    · exact absurd h (by simp [sameArcs, symm])
    · exact .inr h

/-- The arcs of the least marking that are not passing are the edges from end to end that are no
such edge of the other code. -/
theorem natCard_unmatched_sameArcs (hf : D.numFreeCircles = 0) (hf' : D'.numFreeCircles = 0)
    (hin : D'.isInward = D.isInward) :
    Nat.card {j // (sameArcs (Marking.minimal D) (Marking.minimal D')).arcs j = none} =
      Nat.card {o : Fin b // isSource D (.inr o) = true ∧ (D.edge (.inr o)).isRight ∧
        Sum.map (fun _ => ()) id (D'.edge (.inr o)) ≠ Sum.map (fun _ => ()) id
          (D.edge (.inr o))} := by
  obtain ⟨e, he⟩ := Marking.exists_minimal_endArcs D hf
  obtain ⟨e', he'⟩ := Marking.exists_minimal_endArcs D' hf'
  refine Nat.card_congr ((e.subtypeEquiv (p := fun o => Sum.map (fun _ => ()) id
    (D'.edge (.inr o.1)) ≠ Sum.map (fun _ => ()) id (D.edge (.inr o.1))) fun o => ?_).symm.trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter
        (fun o => isSource D (.inr o) = true ∧ (D.edge (.inr o)).isRight)
        (fun o => Sum.map (fun _ => ()) id (D'.edge (.inr o)) ≠
          Sum.map (fun _ => ()) id (D.edge (.inr o)))).trans
        (Equiv.subtypeEquivRight fun o => and_assoc)))
  obtain ⟨q, hq, hget⟩ := he o
  rw [sameArcs_arcs_eq_none_iff]
  refine ⟨fun h j' => ?_, fun h heq => ?_⟩
  · rintro ⟨a, a', ha, ha'⟩
    obtain rfl := X_injective (C_injective _ _ ((congrArg Prod.snd (hget.symm.trans ha))))
    obtain rfl := X_injective (C_injective _ _ ((congrArg Prod.fst (hget.symm.trans ha))))
    obtain ⟨⟨o', h₁, h₂⟩, rfl⟩ := e'.surjective j'
    obtain ⟨q', hq', hget'⟩ := he' ⟨o', h₁, h₂⟩
    obtain rfl := X_injective (C_injective _ _ ((congrArg Prod.snd (hget'.symm.trans ha'))))
    obtain rfl := X_injective (C_injective _ _ ((congrArg Prod.fst (hget'.symm.trans ha'))))
    exact h ((congrArg (Sum.map (fun _ => ()) id) hq').trans
      (congrArg (Sum.map (fun _ => ()) id) hq).symm)
  · rw [hq] at heq
    rcases hq' : D'.edge (.inr o.1) with y | q'
    · rw [hq'] at heq; exact Sum.inl_ne_inr heq
    · rw [hq'] at heq
      obtain rfl : q' = q := Sum.inr_injective heq
      have hs : isSource D' (.inr o.1) = true :=
        (show D'.isInward o.1 = D.isInward o.1 by rw [hin]).trans o.2.1
      obtain ⟨p, hp, hget'⟩ := he' ⟨o.1, hs, by rw [hq']; rfl⟩
      obtain rfl : q' = p := Sum.inr_injective (hq'.symm.trans hp)
      exact h (e' ⟨o.1, hs, by rw [hq']; rfl⟩) ⟨o.1, q', hget, hget'⟩

end MarkingMatching

end Canon.LinkHomology.KhovanovRozansky

end
