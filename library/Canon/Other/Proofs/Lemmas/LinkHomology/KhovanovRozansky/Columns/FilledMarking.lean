import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CutSuccessor
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluedRows

/-!
# The marking of a cut diagram

A marking of a cut diagram is filled from markings of the pieces when its marks are theirs, one at
each point where an arc meets a hole and one on each closed arc, in that order along the strands.
Then the variable at a slot is that of the piece, with the mark at a hole for the boundary point,
and the arcs are those of the pieces, one for each arc of the arc diagram and one round each
closed arc. So every piece is, with its marking, a part of the marked diagram.

## Main definitions

* `FilledMarking`: such a marking;
* `FilledMarking.piecePoint`: the variables of a piece in it;
* `FilledMarking.arcEquiv`: its arcs.

## Main results

* `nonempty_filledMarking`;
* `FilledMarking.slotVariable_crossing`, `FilledMarking.get_arcEquiv`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan CutMarking MvPolynomial Equiv

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}

/-- A list of values in some order is enumerated by any type with the same values. -/
lemma exists_equiv_get_eq {α ι : Type*} [Fintype ι] (f : ι → α) (L : List α)
    (h : (L : Multiset α) = ∑ x, {f x}) : ∃ e : ι ≃ Fin L.length, ∀ x, L.get (e x) = f x := by
  classical
  have hL : ((Finset.univ.toList.map f : List α) : Multiset α) = L := by
    rw [h, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]
    generalize (Finset.univ : Finset ι).val = s
    induction s using Multiset.induction with
    | empty => rfl
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← ih, Multiset.singleton_add]
  have hp : (Finset.univ.toList.map f).Perm L := Multiset.coe_eq_coe.1 hL
  let e := (((Finset.univ : Finset ι).nodup_toList.getEquivOfForallMemList _ fun x =>
    Finset.mem_toList.2 (Finset.mem_univ x)).symm.trans
      (finCongr (List.length_map f).symm)).trans
    (Equiv.ofBijective hp.idxBij ⟨hp.idxBij_injective, hp.idxBij_surjective⟩)
  refine ⟨e, fun x => ?_⟩
  simp only [List.get_eq_getElem]
  refine (hp.getElem_idxBij_eq_getElem _).trans ?_
  simp

variable (c : Cut A T D) (hdir : A.IsDirected (fun i => (T i).isInward) D.isInward)
  (ν : ∀ i, Marking (T i))

/-- A marking of a cut diagram filled from markings of the pieces: its marks are theirs, the
points at the holes and one on each closed arc, in the order that these give and on the free
circles that the cut makes their lines. -/
structure FilledMarking where
  /-- The marking. -/
  marking : Marking D
  /-- Its marks. -/
  mark : Name A ν ≃ marking.InternalMark
  next_eq : ∀ z, marking.next (Sum.map id mark z) = Sum.map id mark (successor c hdir ν z)
  circleMarks_pos : ∀ f, 0 < marking.circleMarks f
  lineOf_eq : ∀ n p, mark n = .inr p → lineOf c ν (.inr n) = circleLine (c.circle.symm p.1)

/-- Markings of the pieces, each free circle marked, fill a marking. -/
theorem nonempty_filledMarking (hν : ∀ i f, 0 < (ν i).circleMarks f) :
    Nonempty (FilledMarking c hdir ν) :=
  let ⟨μ, e, he, hpos, hline⟩ := exists_marking c hdir ν hν
  ⟨⟨μ, e, he, hpos, hline⟩⟩

namespace FilledMarking

variable {c hdir ν} (F : FilledMarking c hdir ν)

/-- The variables of a piece in the filled marking: a boundary point is the mark at its hole. -/
def piecePoint (i : Fin d) : (ν i).Ring →+* F.marking.Ring :=
  gluedPoint (ι := Fin (k i)) (fun j => X j) (fun j => F.mark (.inl ⟨i, j⟩))
    fun m => F.mark (.inr (.inr ⟨i, m⟩))

lemma piecePoint_X (i : Fin d) (m : (ν i).InternalMark) :
    F.piecePoint i (X m) = X (F.mark (.inr (.inr ⟨i, m⟩))) :=
  eval₂Hom_X' _ _ _

lemma piecePoint_C_X (i : Fin d) (j : Fin (k i)) :
    F.piecePoint i (C (X j)) = X (F.mark (.inl ⟨i, j⟩)) := by
  simp [piecePoint, gluedPoint, Gluing.subst]

/-- The variable at a point of the arc diagram. -/
def codePoint : Point k l → F.marking.Ring :=
  Sum.elim (fun y => X (F.mark (.inl y))) fun o => C (X o)

lemma itemTail_edgeAt {p : (Fin D.numCrossings × Fin 4) ⊕ Fin l} (h : isSource D p = true) :
    F.marking.itemTail (.inl (edgeAt p)) = F.marking.endPoint p := by
  simp [Marking.itemTail, edgeAt, h]

lemma itemHead_edgeAt {p : (Fin D.numCrossings × Fin 4) ⊕ Fin l} (h : isSource D p = false) :
    F.marking.itemHead (.inl (edgeAt p)) = F.marking.endPoint p := by
  simp [Marking.itemHead, edgeAt, h, D.edge_edge]

lemma itemTail_startEquiv_piece (i : Fin d) (v : (ν i).Item) :
    F.marking.itemTail (Sum.map id F.mark (startEquiv c ν (.inl ⟨i, v⟩))) =
      ((ν i).itemTail v).map (F.piecePoint i) := by
  rcases v with ⟨y | j, hx⟩ | m
  · show F.marking.itemTail (.inl (edgeAt (place c (.inl ⟨i, y⟩)))) = _
    rw [F.itemTail_edgeAt ((leaves_remainingIncl c (.inl ⟨i, y⟩)).symm.trans hx)]
    rfl
  · show [X (F.mark (.inl ⟨i, j⟩))] = List.map _ [C (X j)]
    simp [piecePoint_C_X]
  · show [X (F.mark (.inr (.inr ⟨i, m⟩)))] = List.map _ [X m]
    simp [piecePoint_X]

lemma itemHead_endEquiv_piece (i : Fin d) (v : (ν i).Item) :
    F.marking.itemHead (Sum.map id F.mark (endEquiv c hdir ν (.inl ⟨i, v⟩))) =
      ((ν i).itemHead v).map (F.piecePoint i) := by
  rcases v with x | m
  · show F.marking.itemHead (Sum.map id F.mark
      (Sum.map id Sum.inl (itemAt c (Sum.inl ⟨i, (T i).edge x.1⟩)))) =
        ((ν i).endPoint ((T i).edge x.1)).map (F.piecePoint i)
    have hs : isSource (T i) ((T i).edge x.1) = false := by rw [isSource_edge, x.2]; rfl
    rcases hy : (T i).edge x.1 with y | j <;> rw [hy] at hs
    · show F.marking.itemHead (.inl (edgeAt (place c (.inl ⟨i, y⟩)))) = _
      rw [F.itemHead_edgeAt ((leaves_remainingIncl c (.inl ⟨i, y⟩)).symm.trans hs)]
      rfl
    · show [X (F.mark (.inl ⟨i, j⟩))] = List.map _ [C (X j)]
      simp [piecePoint_C_X]
  · show [X (F.mark (.inr (.inr ⟨i, m⟩)))] = List.map _ [X m]
    simp [piecePoint_X]

lemma itemTail_startEquiv_arc (z : {z : Point k l // leaves (T := T) D (.inr z) = true}) :
    F.marking.itemTail (Sum.map id F.mark (startEquiv c ν (.inr (.inl z)))) =
      [F.codePoint z.1] := by
  obtain ⟨y | o, hz⟩ := z
  · rfl
  · show F.marking.itemTail (.inl (edgeAt (place c (.inr o)))) = _
    rw [F.itemTail_edgeAt (show isSource D (place c (.inr o)) = true from hz)]
    rfl

include hdir in
lemma leaves_arc {z : Point k l} (hz : leaves (T := T) D (.inr z) = true) :
    leaves (T := T) D (.inr (A.arc z)) = false :=
  (leaves_joined hdir (.inr z)).trans (by rw [hz]; rfl)

lemma itemHead_endEquiv_arc (z : {z : Point k l // leaves (T := T) D (.inr z) = true}) :
    F.marking.itemHead (Sum.map id F.mark (endEquiv c hdir ν (.inr (.inl z)))) =
      [F.codePoint (A.arc z.1)] := by
  show F.marking.itemHead (Sum.map id F.mark
    (Sum.map id Sum.inl (itemAt c (Sum.inr (A.arc z.1))))) = _
  have hs := leaves_arc (hdir := hdir) z.2
  rcases hy : A.arc z.1 with y | o <;> rw [hy] at hs
  · rfl
  · show F.marking.itemHead (.inl (edgeAt (place c (.inr o)))) = _
    rw [F.itemHead_edgeAt (show isSource D (place c (.inr o)) = false from hs)]
    rfl

lemma next_startEquiv (u : Step A D ν) :
    F.marking.next (Sum.map id F.mark (startEquiv c ν u)) =
      Sum.map id F.mark (endEquiv c hdir ν (stepNext ν u)) := by
  rw [F.next_eq, successor_startEquiv]

/-- The variable at a slot of a crossing of a piece is that of the piece. -/
theorem slotVariable_crossing (i : Fin d) (x : Fin (T i).numCrossings) (s : Fin 4) :
    F.marking.slotVariable (c.crossing ⟨i, x⟩, s) =
      F.piecePoint i ((ν i).slotVariable (x, s)) := by
  have hs : isSource D (.inl (c.crossing ⟨i, x⟩, s)) = isSource (T i) (.inl (x, s)) :=
    (leaves_remainingIncl c (.inl ⟨i, (x, s)⟩)).symm
  refine (List.cons.inj (?_ : [_] = [_])).1
  cases h : isSource (T i) (.inl (x, s))
  · let v : DiagramEdge (T i) := ⟨(T i).edge (.inl (x, s)), by rw [isSource_edge, h]; rfl⟩
    rw [← F.marking.itemTail_next_symm_target _ (hs.trans h)]
    have hv : (Sum.inl ⟨D.edge (.inl (c.crossing ⟨i, x⟩, s)), by
        rw [isSource_edge, hs, h]; rfl⟩ : F.marking.Item) =
        Sum.map id F.mark (endEquiv c hdir ν (.inl ⟨i, .inl v⟩)) := by
      show _ = Sum.map id F.mark
        (Sum.map id Sum.inl (itemAt c (Sum.inl ⟨i, (T i).edge v.1⟩)))
      rw [show (T i).edge v.1 = .inl (x, s) from (T i).edge_edge _]
      show _ = Sum.inl (edgeAt (place c (.inl ⟨i, (x, s)⟩)))
      rw [edgeAt, dif_neg (by
        show ¬ isSource D (.inl (c.crossing ⟨i, x⟩, s)) = true
        rw [hs, h]
        simp)]
      rfl
    rw [hv]
    have hprev : F.marking.next.symm (Sum.map id F.mark (endEquiv c hdir ν (.inl ⟨i, .inl v⟩))) =
        Sum.map id F.mark (startEquiv c ν (.inl ⟨i, (ν i).next.symm (.inl v)⟩)) := by
      rw [Equiv.symm_apply_eq, next_startEquiv]
      simp [stepNext]
    rw [hprev, itemTail_startEquiv_piece, (ν i).itemTail_next_symm_target _ h]
    rfl
  · let v : DiagramEdge (T i) := ⟨.inl (x, s), h⟩
    rw [← F.marking.itemHead_next_source _ (hs.trans h)]
    have hv : (Sum.inl ⟨.inl (c.crossing ⟨i, x⟩, s), hs.trans h⟩ : F.marking.Item) =
        Sum.map id F.mark (startEquiv c ν (.inl ⟨i, .inl v⟩)) := by
      show _ = Sum.inl (edgeAt (place c (.inl ⟨i, (x, s)⟩)))
      rw [edgeAt, dif_pos (show isSource D (place c (.inl ⟨i, (x, s)⟩)) = true from hs.trans h)]
      rfl
    rw [hv, next_startEquiv]
    show F.marking.itemHead (Sum.map id F.mark
      (endEquiv c hdir ν (.inl ⟨i, (ν i).next (.inl v)⟩))) = _
    rw [itemHead_endEquiv_piece, (ν i).itemHead_next_source _ h]
    rfl

/-- The arcs: those of the pieces, those of the arc diagram and the closed arcs. -/
abbrev ArcName (A : ArcCode k l) (D : VirtualTangleDiagram l) (ν : ∀ i, Marking (T i)) : Type :=
  (Σ i, Fin (ν i).arcs.length) ⊕ {z : Point k l // leaves (T := T) D (.inr z) = true} ⊕
    Fin A.numFreeCircles

/-- The two variables of each arc. -/
def arcPoints : ArcName A D ν → F.marking.Ring × F.marking.Ring :=
  Sum.elim (fun p => Prod.map (F.piecePoint p.1) (F.piecePoint p.1) ((ν p.1).arcs.get p.2))
    (Sum.elim (fun z => (F.codePoint (A.arc z.1), F.codePoint z.1))
      fun a => (X (F.mark (.inr (.inl a))), X (F.mark (.inr (.inl a)))))

theorem exists_arcEquiv : ∃ e : ArcName A D ν ≃ Fin F.marking.arcs.length,
    ∀ r, F.marking.arcs.get (e r) = F.arcPoints r := by
  classical
  refine exists_equiv_get_eq F.arcPoints _ ?_
  have hmap : Function.Bijective
      (fun u : Step A D ν => (Sum.map id F.mark (startEquiv c ν u) : F.marking.Item)) :=
    (((Equiv.refl _).sumCongr F.mark).bijective).comp (startEquiv c ν).bijective
  rw [F.marking.coe_arcs, ← (Equiv.ofBijective _ hmap).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_sigma]
  have hitem : ∀ u, F.marking.itemArcs ((Equiv.ofBijective _ hmap) u) =
      (F.marking.itemHead (Sum.map id F.mark (endEquiv c hdir ν (stepNext ν u)))).flatMap
        fun p => (F.marking.itemTail (Sum.map id F.mark (startEquiv c ν u))).map (Prod.mk p) :=
    fun u => by rw [Marking.itemArcs, Equiv.ofBijective_apply, next_startEquiv]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ v : (ν i).Item, F.marking.itemArcs ((Equiv.ofBijective _ hmap) (.inl ⟨i, v⟩)) =
        ((ν i).itemArcs v).map (Prod.map (F.piecePoint i) (F.piecePoint i)) := fun v => by
      rw [hitem, itemTail_startEquiv_piece]
      show (F.marking.itemHead (Sum.map id F.mark
        (endEquiv c hdir ν (.inl ⟨i, (ν i).next v⟩)))).flatMap _ = _
      rw [itemHead_endEquiv_piece, Marking.itemArcs, List.flatMap_map, List.map_flatMap]
      simp [List.map_map, Function.comp_def]
    simp only [h, ← Multiset.map_coe]
    rw [← Multiset.coe_mapAddMonoidHom, ← map_sum, ← (ν i).coe_arcs, Multiset.coe_mapAddMonoidHom,
      Multiset.map_coe]
    conv_lhs => rw [← List.ofFn_get (ν i).arcs, List.map_ofFn]
    rw [Finset.sum_eq_multiset_sum]
    rw [← Fin.univ_val_map]
    generalize (Finset.univ : Finset (Fin (ν i).arcs.length)).val = s
    induction s using Multiset.induction with
    | empty => rfl
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← ih, Multiset.singleton_add]
      rfl
  · congr 1 <;> refine Finset.sum_congr rfl fun z _ => ?_
    · rw [hitem, show stepNext ν (.inr (.inl z)) = .inr (.inl z) from rfl, itemHead_endEquiv_arc,
        itemTail_startEquiv_arc]
      rfl
    · rw [hitem]
      rfl

/-- The arcs of the filled marking. -/
def arcEquiv : ArcName A D ν ≃ Fin F.marking.arcs.length :=
  F.exists_arcEquiv.choose

/-- The two variables of an arc of the filled marking. -/
theorem get_arcEquiv (r : ArcName A D ν) : F.marking.arcs.get (F.arcEquiv r) = F.arcPoints r :=
  F.exists_arcEquiv.choose_spec r

end FilledMarking

end Canon.LinkHomology.KhovanovRozansky
