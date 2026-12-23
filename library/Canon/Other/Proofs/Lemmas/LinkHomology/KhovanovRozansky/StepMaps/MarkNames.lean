import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.LinkArcs
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingOfLists

/-!
# Marks of a link diagram by names

The marks on a link diagram may be named: for each edge and free circle a list of names, in order,
each name being used once. The arcs of the marking that this gives are the pairs of names next to
each other in these lists, and the mark at a slot has the first or the last name of its edge.

## Main definitions

* `MarkNames`: names along the edges and round the circles;
* `MarkNames.marking`, `MarkNames.markEquiv`: the marking, and the mark of each name;
* `MarkNames.IsArc`, `MarkNames.slotName`: adjacent names and the name at a slot.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

/-- The edge or free circle of a point of a diagram, a slot naming the edge at it. -/
def pointMark (D : LinkDiagram) : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → Mark D :=
  Sum.elim (markAt D) Sum.inr

variable {D : LinkDiagram}

lemma markAt_of_isOutgoing {y : Fin D.numCrossings × Fin 4} (h : D.isOutgoing y = true) :
    markAt D y = .inl ⟨y, h⟩ :=
  dif_pos h

lemma markAt_eq_inl_iff (y : Fin D.numCrossings × Fin 4)
    (x : {x : Fin D.numCrossings × Fin 4 // D.isOutgoing x = true}) :
    markAt D y = .inl x ↔ x.1 = y ∨ x.1 = D.edge y := by
  constructor
  · intro h
    unfold markAt at h
    split at h <;> obtain rfl := Sum.inl.inj h
    exacts [.inl rfl, .inr rfl]
  · rintro (h | h)
    · subst h
      exact markAt_of_isOutgoing x.2
    · rw [← markAt_edge, ← h]
      exact markAt_of_isOutgoing x.2

/-- A name for each mark: the names along each edge in its direction and round each free circle,
with the edge or circle of each name. -/
structure MarkNames (D : LinkDiagram) (K : Type*) where
  /-- The names along an edge or round a circle. -/
  list : Mark D → List K
  /-- The edge or circle of a name. -/
  owner : K → Mark D
  list_ne_nil : ∀ z, list z ≠ []
  nodup : ∀ z, (list z).Nodup
  mem_list : ∀ k z, k ∈ list z ↔ owner k = z

namespace MarkNames

variable {K : Type*} (N : MarkNames D K)

lemma owner_of_mem {k : K} {z : Mark D} (h : k ∈ N.list z) : N.owner k = z := (N.mem_list k z).1 h

/-- The edge or circle of an edge of the diagram as a tangle diagram without boundary. -/
def edgeMark (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) : Mark D :=
  match x with
  | ⟨.inl y, h⟩ => .inl ⟨y, h⟩
  | ⟨.inr i, _⟩ => i.elim0

lemma exists_marking :
    ∃ (μ : LinkMarking D) (e : K ≃ μ.InternalMark),
      (∀ x, μ.edgePoints x = (N.list (edgeMark x)).map fun k => X (e k)) ∧
      ∀ f, μ.circlePoints f = (N.list (.inr f)).map fun k => X (e k) := by
  obtain ⟨μ, e, hP, hQ, -⟩ := Marking.exists_marking_of_lists
    (D := VirtualTangleDiagram.ofLinkDiagram D) (fun x => N.list (edgeMark x))
    (fun f => N.list (.inr f))
    (fun x _ _ _ _ => N.list_ne_nil _)
    (fun k => by
      rcases h : N.owner k with y | f
      · exact .inl ⟨⟨.inl y.1, y.2⟩, (N.mem_list k _).2 h⟩
      · exact .inr ⟨f, (N.mem_list k _).2 h⟩)
    (fun x => N.nodup _) (fun f => N.nodup _)
    (fun x x' k h h' => by
      obtain ⟨y | i, hx⟩ := x
      swap
      · exact i.elim0
      obtain ⟨y' | i, hx'⟩ := x'
      swap
      · exact i.elim0
      have := (N.owner_of_mem h).symm.trans (N.owner_of_mem h')
      simp only [edgeMark, Sum.inl.injEq] at this
      obtain rfl : y = y' := congrArg Subtype.val this
      rfl)
    (fun f f' k h h' => Sum.inr.inj ((N.owner_of_mem h).symm.trans (N.owner_of_mem h')))
    (fun x f k h h' => by
      obtain ⟨y | i, hx⟩ := x
      · exact Sum.inl_ne_inr ((N.owner_of_mem h).symm.trans (N.owner_of_mem h'))
      · exact i.elim0)
  refine ⟨μ, e, fun x => ?_, hQ⟩
  have hend : ∀ z, μ.endPoint z = [] := fun z => by
    rcases z with y | i
    · rfl
    · exact i.elim0
  rw [hP, hend, hend, List.nil_append, List.append_nil]

/-- The marking with a mark for each name. -/
def marking : LinkMarking D := N.exists_marking.choose

/-- The mark of a name. -/
def markEquiv : K ≃ N.marking.InternalMark := N.exists_marking.choose_spec.choose

/-- The variable of a name. -/
def variableOf (k : K) : N.marking.Ring := X (N.markEquiv k)

lemma variableOf_injective : Function.Injective N.variableOf := fun _ _ h =>
  N.markEquiv.injective (X_injective h)

lemma edgePoints_eq (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) :
    N.marking.edgePoints x = (N.list (edgeMark x)).map N.variableOf :=
  N.exists_marking.choose_spec.choose_spec.1 x

lemma circlePoints_eq (f : Fin D.numFreeCircles) :
    N.marking.circlePoints f = (N.list (.inr f)).map N.variableOf :=
  N.exists_marking.choose_spec.choose_spec.2 f

lemma circleMarks_pos (f : Fin D.numFreeCircles) : 0 < N.marking.circleMarks f := by
  have h := congrArg List.length (N.circlePoints_eq f)
  simp only [Marking.circlePoints, List.length_ofFn, List.length_map] at h
  exact (List.length_pos_iff.2 (N.list_ne_nil (.inr f))).trans_eq h.symm

/-- The mark of a name lies on the edge or circle of the name. -/
lemma markLiesOn_iff (k : K) (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    N.marking.MarkLiesOn (N.markEquiv k) p ↔ N.owner k = pointMark D p := by
  have key : N.owner k = (N.marking.toMark (N.markEquiv k)) := by
    rcases hm : N.markEquiv k with ⟨⟨y | i, hy⟩, j⟩ | ⟨f, j⟩
    · refine N.owner_of_mem ?_
      have h : N.variableOf k ∈ N.marking.edgePoints ⟨.inl y, hy⟩ := by
        rw [LinkMarking.edgePoints_ofLink, List.mem_ofFn]
        exact ⟨j, by rw [variableOf, hm]⟩
      rw [N.edgePoints_eq, List.mem_map] at h
      obtain ⟨k', hk', he⟩ := h
      exact N.variableOf_injective he ▸ hk'
    · exact i.elim0
    · refine N.owner_of_mem ?_
      have h : N.variableOf k ∈ N.marking.circlePoints f := by
        rw [Marking.circlePoints, List.mem_ofFn]
        exact ⟨j, by rw [variableOf, hm]⟩
      rw [show N.marking.circlePoints f = _ from N.circlePoints_eq f, List.mem_map] at h
      obtain ⟨k', hk', he⟩ := h
      exact N.variableOf_injective he ▸ hk'
  rw [key]
  rcases N.markEquiv k with ⟨⟨y | i, hy⟩, j⟩ | ⟨f, j⟩
  · rcases p with z | g
    · show (Sum.inl y : (Fin D.numCrossings × Fin 4) ⊕ Fin 0) = .inl z ∨
        (Sum.inl y : (Fin D.numCrossings × Fin 4) ⊕ Fin 0) = .inl (D.edge z) ↔ _
      exact ((or_congr ⟨Sum.inl.inj, fun h => congrArg _ h⟩ ⟨Sum.inl.inj, fun h => congrArg _ h⟩
        ).trans (markAt_eq_inl_iff z ⟨y, hy⟩).symm).trans eq_comm
    · simp [LinkMarking.MarkLiesOn, LinkMarking.toMark, pointMark]
  · exact i.elim0
  · rcases p with z | g
    · simp only [LinkMarking.MarkLiesOn, LinkMarking.toMark, pointMark, Sum.elim_inl, false_iff,
        markAt]
      split <;> exact Sum.inr_ne_inl
    · exact ⟨fun h => congrArg Sum.inr h, Sum.inr.inj⟩

/-- Two names are next to each other, the first after the second, in the list of an edge or
circle. -/
def IsArc (a b : K) : Prop :=
  (∃ y, (a, b) ∈ (N.list (.inl y)).tail.zip (N.list (.inl y))) ∨
    ∃ f, (a, b) ∈ ((N.list (.inr f)).rotate 1).zip (N.list (.inr f))

lemma arcs_iff (p : N.marking.Ring × N.marking.Ring) :
    p ∈ N.marking.arcs ↔ ∃ a b, N.IsArc a b ∧ p = (N.variableOf a, N.variableOf b) := by
  have hc : ∀ f : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles,
      N.marking.circleArcs f =
        (((N.list (.inr f)).rotate 1).zip (N.list (.inr f))).map
          (Prod.map N.variableOf N.variableOf) := fun f => by
    rw [Marking.circleArcs, show N.marking.circlePoints f = _ from N.circlePoints_eq f,
      ← List.map_rotate, List.zip_map]
  simp only [Marking.arcs, List.mem_append, List.mem_flatMap, Marking.mem_edgeList,
    List.mem_finRange, true_and, Marking.edgeArcs, hc, N.edgePoints_eq,
    Marking.zip_tail_map, List.mem_map]
  constructor
  · rintro (⟨x, q, hq, rfl⟩ | ⟨f, q, hq, rfl⟩)
    · obtain ⟨y | i, hx⟩ := x
      · exact ⟨q.1, q.2, .inl ⟨⟨y, hx⟩, hq⟩, rfl⟩
      · exact i.elim0
    · exact ⟨q.1, q.2, .inr ⟨f, hq⟩, rfl⟩
  · rintro ⟨a, b, ⟨y, h⟩ | ⟨f, h⟩, rfl⟩
    · exact .inl ⟨⟨.inl y.1, y.2⟩, (a, b), h, rfl⟩
    · exact .inr ⟨f, (a, b), h, rfl⟩

lemma exists_arc (j : Fin N.marking.arcs.length) :
    ∃ a b, N.IsArc a b ∧ N.marking.arcs.get j = (N.variableOf a, N.variableOf b) :=
  (N.arcs_iff _).1 (List.get_mem _ _)

lemma arc_index_unique {j j' : Fin N.marking.arcs.length}
    (h : N.marking.arcs.get j = N.marking.arcs.get j') : j = j' :=
  N.marking.nodup_arcs.injective_get h

lemma isArc_owner {a b : K} (h : N.IsArc a b) : N.owner a = N.owner b := by
  rcases h with ⟨y, h⟩ | ⟨f, h⟩ <;> obtain ⟨ha, hb⟩ := List.of_mem_zip h
  · rw [N.owner_of_mem (List.mem_of_mem_tail ha), N.owner_of_mem hb]
  · rw [N.owner_of_mem (List.mem_rotate.1 ha), N.owner_of_mem hb]

lemma zip_fst_unique {α β : Type*} {l : List α} {l' : List β} (hl : l.Nodup) {a : α} {b c : β}
    (hb : (a, b) ∈ l.zip l') (hc : (a, c) ∈ l.zip l') : b = c := by
  obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
  rw [List.getElem_zip] at hib hjc
  obtain ⟨hi₁, hi₂⟩ := Prod.ext_iff.1 hib
  obtain ⟨hj₁, hj₂⟩ := Prod.ext_iff.1 hjc
  obtain rfl := hl.getElem_inj_iff.1 (hi₁.trans hj₁.symm)
  exact hi₂.symm.trans hj₂

lemma zip_snd_unique {α β : Type*} {l : List α} {l' : List β} (hl : l'.Nodup) {a b : α} {c : β}
    (ha : (a, c) ∈ l.zip l') (hb : (b, c) ∈ l.zip l') : a = b := by
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
  rw [List.getElem_zip] at hia hjb
  obtain ⟨hi₁, hi₂⟩ := Prod.ext_iff.1 hia
  obtain ⟨hj₁, hj₂⟩ := Prod.ext_iff.1 hjb
  obtain rfl := hl.getElem_inj_iff.1 (hi₂.trans hj₂.symm)
  exact hi₁.symm.trans hj₁

/-- On an edge the arcs are read off its list. -/
lemma isArc_iff_of_owner_inl {a b : K}
    {y : {x : Fin D.numCrossings × Fin 4 // D.isOutgoing x = true}} (hb : N.owner b = .inl y) :
    N.IsArc a b ↔ (a, b) ∈ (N.list (.inl y)).tail.zip (N.list (.inl y)) := by
  refine ⟨?_, fun h => .inl ⟨y, h⟩⟩
  rintro (⟨z, h⟩ | ⟨f, h⟩)
  · obtain rfl := Sum.inl.inj (hb.symm.trans (N.owner_of_mem (List.of_mem_zip h).2))
    exact h
  · exact absurd (hb.symm.trans (N.owner_of_mem (List.of_mem_zip h).2)) Sum.inl_ne_inr

/-- On a circle the arcs are read off its list. -/
lemma isArc_iff_of_owner_inr {a b : K} {f : Fin D.numFreeCircles} (hb : N.owner b = .inr f) :
    N.IsArc a b ↔ (a, b) ∈ ((N.list (.inr f)).rotate 1).zip (N.list (.inr f)) := by
  refine ⟨?_, fun h => .inr ⟨f, h⟩⟩
  rintro (⟨z, h⟩ | ⟨g, h⟩)
  · exact absurd (hb.symm.trans (N.owner_of_mem (List.of_mem_zip h).2)) Sum.inr_ne_inl
  · obtain rfl := Sum.inr.inj (hb.symm.trans (N.owner_of_mem (List.of_mem_zip h).2))
    exact h

lemma isArc_right_unique {a b c : K} (h : N.IsArc a b) (h' : N.IsArc a c) : b = c := by
  have ho := N.isArc_owner h
  have ho' := N.isArc_owner h'
  rcases hz : N.owner a with y | f <;> rw [hz] at ho ho'
  · rw [N.isArc_iff_of_owner_inl ho.symm] at h
    rw [N.isArc_iff_of_owner_inl ho'.symm] at h'
    exact zip_fst_unique ((N.nodup _).sublist (List.tail_sublist _)) h h'
  · rw [N.isArc_iff_of_owner_inr ho.symm] at h
    rw [N.isArc_iff_of_owner_inr ho'.symm] at h'
    exact zip_fst_unique (List.nodup_rotate.2 (N.nodup _)) h h'

lemma isArc_left_unique {a b c : K} (h : N.IsArc a c) (h' : N.IsArc b c) : a = b := by
  rcases hz : N.owner c with y | f
  · rw [N.isArc_iff_of_owner_inl hz] at h h'
    exact zip_snd_unique (N.nodup _) h h'
  · rw [N.isArc_iff_of_owner_inr hz] at h h'
    exact zip_snd_unique (N.nodup _) h h'

/-- The name at a slot. -/
def slotName (y : Fin D.numCrossings × Fin 4) : K :=
  if D.isOutgoing y = true then (N.list (markAt D y)).head (N.list_ne_nil _)
  else (N.list (markAt D y)).getLast (N.list_ne_nil _)

lemma owner_slotName (y : Fin D.numCrossings × Fin 4) : N.owner (N.slotName y) = markAt D y := by
  refine N.owner_of_mem ?_
  unfold slotName
  split
  exacts [List.head_mem _, List.getLast_mem _]

lemma slotVariable_eq (y : Fin D.numCrossings × Fin 4) :
    N.marking.slotVariable y = N.variableOf (N.slotName y) := by
  unfold slotName
  by_cases h : D.isOutgoing y = true
  · rw [if_pos h]
    refine (dif_pos (show isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true from h)
      ).trans ?_
    simp only [N.edgePoints_eq, List.head_map, markAt_of_isOutgoing h]
    rfl
  · rw [if_neg h]
    refine (dif_neg (show ¬ isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true from h)
      ).trans ?_
    simp only [N.edgePoints_eq, List.getLast_map]
    refine congrArg N.variableOf (List.getLast_congr _ _ (congrArg N.list ?_))
    simp only [edgeMark, markAt, dif_neg h]
    rfl

/-- The same names on a diagram whose edges and free circles correspond to those of the first. -/
def comap {D' : LinkDiagram}
    (φ : {x // D'.isOutgoing x = true} ≃ {x // D.isOutgoing x = true})
    (ψ : Fin D'.numFreeCircles ≃ Fin D.numFreeCircles) : MarkNames D' K where
  list w := N.list (Equiv.sumCongr φ ψ w)
  owner k := (Equiv.sumCongr φ ψ).symm (N.owner k)
  list_ne_nil _ := N.list_ne_nil _
  nodup _ := N.nodup _
  mem_list k _ := (N.mem_list k _).trans (Equiv.symm_apply_eq _).symm

lemma comap_isArc {D' : LinkDiagram}
    (φ : {x // D'.isOutgoing x = true} ≃ {x // D.isOutgoing x = true})
    (ψ : Fin D'.numFreeCircles ≃ Fin D.numFreeCircles) (a b : K) :
    (N.comap φ ψ).IsArc a b ↔ N.IsArc a b :=
  or_congr (φ.exists_congr_left.trans (by simp [comap]))
    (ψ.exists_congr_left.trans (by simp [comap]))

end MarkNames

end Canon.LinkHomology.KhovanovRozansky
