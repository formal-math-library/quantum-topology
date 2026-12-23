import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Forget

/-!
# Marks and arcs of a marked link diagram

Each point of a marking of a link diagram is a mark. An arc joins two marks of one edge or circle
and is determined by its tail, and the arcs of the circles come in the order of the circles.

## Main results

* `LinkMarking.arc_ext`: an arc is determined by its tail;
* `LinkMarking.IsOnCircle.index_lt`: the arcs of an earlier circle come first.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The mark at a slot out of which a strand runs is the first on its edge. -/
lemma slotVariable_of_isSource {y : Fin D.numCrossings × Fin 4}
    (h : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    μ.slotVariable y = X (.inl ⟨⟨.inl y, h⟩, ⟨0, μ.edgeMarks_pos_of_link _⟩⟩) := by
  refine (dif_pos h).trans ?_
  simp only [μ.edgePoints_ofLink, List.head_eq_getElem, List.getElem_ofFn]

/-- The mark at a slot into which a strand runs is on the edge that leaves the other end. -/
lemma exists_slotVariable_of_not_isSource {y : Fin D.numCrossings × Fin 4}
    (h : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    ∃ (h' : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (D.edge y)) = true)
      (k : Fin (μ.edgeMarks ⟨.inl (D.edge y), h'⟩)),
      μ.slotVariable y = X (.inl ⟨⟨.inl (D.edge y), h'⟩, k⟩) := by
  have hm : ∀ x, ∃ k, (μ.edgePoints x).getLast (μ.edgePoints_ne_nil x) = X (.inl ⟨x, k⟩) := by
    intro x
    have := List.getLast_mem (μ.edgePoints_ne_nil x)
    simp only [μ.edgePoints_ofLink, List.mem_ofFn] at this ⊢
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk.symm⟩
  refine ⟨?_, ?_⟩
  · show isSource _ ((VirtualTangleDiagram.ofLinkDiagram D).edge (.inl y)) = true
    rw [isSource_edge]
    simpa using h
  · obtain ⟨k, hk⟩ := hm _
    exact ⟨k, (dif_neg h).trans hk⟩

/-- Each slot carries the variable of a mark of an edge. -/
lemma exists_slotVariable_eq (y : Fin D.numCrossings × Fin 4) :
    ∃ (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) (k : Fin (μ.edgeMarks x)),
      μ.slotVariable y = X (.inl ⟨x, k⟩) := by
  by_cases h : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true
  · exact ⟨_, _, μ.slotVariable_of_isSource h⟩
  · obtain ⟨h', k, hk⟩ := μ.exists_slotVariable_of_not_isSource h
    exact ⟨_, k, hk⟩

lemma toMark_neighbour (m : μ.InternalMark) : μ.toMark (μ.neighbour m) = μ.toMark m := by
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  · rfl
  · exact i.elim0
  · rfl

/-- The tail of an arc is a mark, and its head lies on the same edge or circle. -/
lemma exists_arc_eq (j : Fin μ.arcs.length) :
    ∃ m l, μ.arcs.get j = (X m, X l) ∧ μ.toMark m = μ.toMark l := by
  obtain ⟨m, -, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  rcases m with m | m
  · exact ⟨_, _, e, (μ.toMark_neighbour _).symm⟩
  · exact ⟨_, _, e, μ.toMark_neighbour _⟩

/-- An arc is determined by its tail. -/
lemma arc_ext {j j' : Fin μ.arcs.length} (h : (μ.arcs.get j).2 = (μ.arcs.get j').2) : j = j' := by
  obtain ⟨m, hm, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  obtain ⟨m', hm', e'⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j')
  refine μ.nodup_arcs.injective_get (e.trans (Eq.trans ?_ e'.symm))
  rw [e, e'] at h
  rcases m with ⟨x, k⟩ | ⟨f, k⟩ <;> rcases m' with ⟨x', k'⟩ | ⟨f', k'⟩ <;>
    simp only [arcOfMark, neighbour, X_inj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    have h' : (k : ℕ) - 1 = k' - 1 := congrArg Fin.val (eq_of_heq h)
    have h₀ : (k : ℕ) ≠ 0 := hm
    have h₀' : (k' : ℕ) ≠ 0 := hm'
    rw [show k = k' from Fin.ext (by omega)]
  · rw [h]

/-- The arc `j` is one of those on the free circle `f`. -/
def IsOnCircle (j : Fin μ.arcs.length) (f : Fin D.numFreeCircles) : Prop :=
  ∃ i, (μ.arcs.get j).2 = X (.inr ⟨f, i⟩)

lemma IsOnCircle.eq {μ : LinkMarking D} {j : Fin μ.arcs.length} {f f' : Fin D.numFreeCircles}
    (h : μ.IsOnCircle j f) (h' : μ.IsOnCircle j f') : f = f' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨i', hi'⟩ := h'
  exact congrArg Sigma.fst (Sum.inr.inj (X_injective (hi.symm.trans hi')))

/-- An arc on a circle runs to the mark after its tail. -/
lemma IsOnCircle.exists_eq {μ : LinkMarking D} {j : Fin μ.arcs.length}
    {f : Fin D.numFreeCircles} (h : μ.IsOnCircle j f) :
    ∃ i, μ.arcs.get j = (X (μ.neighbour (.inr ⟨f, i⟩)), X (.inr ⟨f, i⟩)) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨m | m, -, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  · rw [e] at hi
    exact absurd (X_injective hi) (by obtain ⟨x, k⟩ := m; exact Sum.inl_ne_inr)
  · rw [e] at hi
    obtain rfl := Sum.inr.inj (X_injective hi)
    exact ⟨i, e⟩

/-- The arcs of an earlier circle come first. -/
lemma IsOnCircle.index_lt {μ : LinkMarking D} {j j' : Fin μ.arcs.length}
    {f f' : Fin D.numFreeCircles} (h : μ.IsOnCircle j f) (h' : μ.IsOnCircle j' f') (hlt : f < f') :
    j < j' := by
  classical
  by_contra hle
  have hlt' : j' < j := lt_of_le_of_ne (not_lt.1 hle) fun e => hlt.ne (h.eq (e ▸ h'))
  let On : μ.Ring × μ.Ring → Fin D.numFreeCircles → Prop :=
    fun a g => ∃ i, a.2 = X (.inr ⟨g, i⟩)
  have hedge : ∀ x, ∀ a ∈ μ.edgeArcs x, ∀ g, ¬On a g := by
    intro x a ha g hg
    rw [μ.edgeArcs_eq] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨_, e⟩ := hg
    exact absurd (X_injective e) Sum.inl_ne_inr
  have hcirc : ∀ g : Fin D.numFreeCircles, ∀ a ∈ μ.circleArcs g, ∀ k, On a k → g = k := by
    intro g a ha k hk
    rw [show μ.circleArcs g = _ from μ.circleArcs_eq g] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨_, e⟩ := hk
    exact congrArg Sigma.fst (Sum.inr.inj (X_injective e))
  have hp : μ.arcs.Pairwise fun a a' => ∀ g g', On a g → On a' g' → g ≤ g' := by
    simp only [Marking.arcs, List.pairwise_append, List.pairwise_flatMap]
    refine ⟨⟨fun x _ => ?_, ?_⟩, ⟨fun g _ => ?_, ?_⟩, ?_⟩
    · exact List.pairwise_iff_forall_sublist.2 fun {a _} hsub g g' hg _ =>
        absurd hg (hedge x a (hsub.subset List.mem_cons_self) g)
    · exact List.pairwise_of_forall fun x _ a ha _ _ g g' hg _ => absurd hg (hedge x a ha g)
    · exact List.pairwise_iff_forall_sublist.2 fun {a a'} hsub k k' hk hk' =>
        le_of_eq ((hcirc g a (hsub.subset List.mem_cons_self) k hk).symm.trans
          (hcirc g a' (hsub.subset (List.mem_cons_of_mem _ List.mem_cons_self)) k' hk'))
    · refine (List.pairwise_lt_finRange _).imp fun {g g'} hlt a ha a' ha' k k' hk hk' => ?_
      obtain rfl := hcirc g a ha k hk
      obtain rfl := hcirc g' a' ha' k' hk'
      exact hlt.le
    · intro a ha a' _ g g' hg _
      obtain ⟨x, -, ha⟩ := List.mem_flatMap.1 ha
      exact absurd hg (hedge x a ha g)
  exact absurd (List.pairwise_iff_get.1 hp j' j hlt' f' f h' h) (not_le.2 hlt)

/-- The first arc of a circle is on it. -/
lemma isOnCircle_circleRow (h : ∀ k, 0 < μ.circleMarks k) (f : Fin D.numFreeCircles) :
    μ.IsOnCircle (μ.circleRow h f) f :=
  ⟨⟨0, h f⟩, congrArg Prod.snd (μ.circleRow_get h f)⟩

end Canon.LinkHomology.KhovanovRozansky.LinkMarking
