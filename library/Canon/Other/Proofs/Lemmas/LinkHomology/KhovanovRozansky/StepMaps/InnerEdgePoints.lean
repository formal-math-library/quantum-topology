import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram

/-!
# The points of a tangle with one mark on each inner edge

With one mark on each edge between crossings the variable at a slot is that mark, or the boundary
point at the other end of its edge. Without crossings and circles the arcs join the boundary
points in pairs.

## Main results

* `Marking.slotVariable_onInnerEdges_mark`, `Marking.slotVariable_onInnerEdges_end`;
* `Marking.mem_arcs_onInnerEdges`, `Marking.nodup_arcs_onInnerEdges`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MvPolynomial

variable {b : ℕ} {T : VirtualTangleDiagram b}

lemma edgeMarks_onInnerEdges_le (x : DiagramEdge T) : (onInnerEdges T).edgeMarks x ≤ 1 := by
  simp only [onInnerEdges]
  split <;> omega

/-- A mark lies on an edge between two slots. -/
lemma exists_innerEdge (hfree : T.numFreeCircles = 0) (m : (onInnerEdges T).InternalMark) :
    ∃ x k y z, m = .inl ⟨x, k⟩ ∧ x.1 = .inl y ∧ T.edge (.inl y) = .inl z := by
  rcases m with ⟨x, k⟩ | ⟨f, -⟩
  · have hk : 0 < (onInnerEdges T).edgeMarks x := Fin.pos k
    have hinner : x.1.isLeft && (T.edge x.1).isLeft := by
      simp only [onInnerEdges] at hk
      split at hk
      · assumption
      · omega
    simp only [Bool.and_eq_true] at hinner
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 hinner.1
    obtain ⟨z, hz⟩ := Sum.isLeft_iff.1 hinner.2
    exact ⟨x, k, y, z, rfl, hy, hy ▸ hz⟩
  · exact (hfree ▸ f).elim0

lemma edgePoints_onInnerEdges_mark {x : DiagramEdge T} {y z : Fin T.numCrossings × Fin 4}
    (hy : x.1 = .inl y) (hz : T.edge (.inl y) = .inl z)
    (k : Fin ((onInnerEdges T).edgeMarks x)) :
    (onInnerEdges T).edgePoints x = [X (.inl ⟨x, k⟩)] := by
  obtain ⟨m, hm⟩ := edgePoints_onInnerEdges_of_inner (x := x) (by rw [hy]; rfl)
    (by rw [hy, hz]; rfl)
  have hmem : (X (.inl ⟨x, k⟩) : (onInnerEdges T).Ring) ∈ (onInnerEdges T).edgePoints x := by
    simp only [edgePoints, List.mem_append, List.mem_ofFn]
    exact .inl (.inr ⟨k, rfl⟩)
  rw [hm, List.mem_singleton] at hmem
  rw [hm, hmem]

/-- At a slot of an edge between crossings is the mark of the edge. -/
lemma slotVariable_onInnerEdges_mark {x : DiagramEdge T} {w z a : Fin T.numCrossings × Fin 4}
    (hw : x.1 = .inl w) (hz : T.edge (.inl w) = .inl z) (ha : a = w ∨ a = z)
    (k : Fin ((onInnerEdges T).edgeMarks x)) :
    (onInnerEdges T).slotVariable a = X (.inl ⟨x, k⟩) := by
  obtain ⟨x₀, hx₀⟩ := x
  change x₀ = _ at hw
  subst hw
  rcases ha with rfl | rfl
  · refine (dif_pos hx₀).trans ?_
    simp [edgePoints_onInnerEdges_mark (x := ⟨.inl a, hx₀⟩) rfl hz k]
  · have hn : ¬ isSource T (.inl a) = true := by
      rw [← hz, isSource_edge, hx₀]
      simp
    have he : T.edge (.inl a) = .inl w := by rw [← hz, T.edge_edge]
    have hx : (⟨T.edge (.inl a), by rw [he]; exact hx₀⟩ : DiagramEdge T) = ⟨.inl w, hx₀⟩ :=
      Subtype.ext he
    refine (dif_neg hn).trans ?_
    simp only [hx, edgePoints_onInnerEdges_mark (x := ⟨.inl w, hx₀⟩) rfl hz k,
      List.getLast_singleton]

/-- At a slot of an edge to the boundary is that boundary point. -/
lemma slotVariable_onInnerEdges_end {a : Fin T.numCrossings × Fin 4} {j : Fin b}
    (hj : T.edge (.inl a) = .inr j) :
    (onInnerEdges T).slotVariable a = C (X j) := by
  unfold slotVariable
  split
  · next h =>
    simp [edgePoints_onInnerEdges_of_outer (x := ⟨.inl a, h⟩) (by simp [hj]), endPoint, hj]
  · next h =>
    have he : T.edge (.inr j) = .inl a := by rw [← hj, T.edge_edge]
    have hsrc : isSource T (.inr j) = true := by
      rw [← hj, isSource_edge]
      simpa using h
    have hx : (⟨T.edge (.inl a), by rw [hj]; exact hsrc⟩ : DiagramEdge T) = ⟨.inr j, hsrc⟩ :=
      Subtype.ext hj
    simp only [hx]
    simp [edgePoints_onInnerEdges_of_outer (x := ⟨.inr j, hsrc⟩) (by simp), endPoint, he]

variable (hcross : T.numCrossings = 0) (hfree : T.numFreeCircles = 0)

include hcross in
lemma exists_inr_eq (x : (Fin T.numCrossings × Fin 4) ⊕ Fin b) : ∃ i, x = .inr i := by
  rcases x with y | i
  · exact (hcross ▸ y.1).elim0
  · exact ⟨i, rfl⟩

include hcross in
lemma edgeArcs_onInnerEdges (x : DiagramEdge T) : ∃ i j, x.1 = .inr i ∧ T.edge (.inr i) = .inr j ∧
    (onInnerEdges T).edgeArcs x = [(C (X j), C (X i))] := by
  obtain ⟨i, hi⟩ := exists_inr_eq hcross x.1
  obtain ⟨j, hj⟩ := exists_inr_eq hcross (T.edge (.inr i))
  refine ⟨i, j, hi, hj, ?_⟩
  simp [edgeArcs, edgePoints_onInnerEdges_of_outer (x := x) (by simp [hi]), endPoint, hi, hj]

include hcross hfree in
/-- The arcs of strands without crossings join their ends. -/
lemma mem_arcs_onInnerEdges {p : (onInnerEdges T).Ring × (onInnerEdges T).Ring} :
    p ∈ (onInnerEdges T).arcs ↔
      ∃ i j, T.isInward i = true ∧ T.edge (.inr i) = .inr j ∧ p = (C (X j), C (X i)) := by
  have hnil : List.finRange T.numFreeCircles = [] := by simp [hfree]
  simp only [arcs, hnil, List.flatMap_nil, List.append_nil, List.mem_flatMap, mem_edgeList,
    true_and]
  constructor
  · rintro ⟨x, hp⟩
    obtain ⟨i, j, hi, hj, he⟩ := edgeArcs_onInnerEdges hcross x
    rw [he, List.mem_singleton] at hp
    exact ⟨i, j, by simpa [hi, isSource] using x.2, hj, hp⟩
  · rintro ⟨i, j, hin, hj, rfl⟩
    refine ⟨⟨.inr i, hin⟩, ?_⟩
    obtain ⟨i', j', hi', hj', he⟩ := edgeArcs_onInnerEdges hcross ⟨.inr i, hin⟩
    obtain rfl := Sum.inr.inj hi'
    obtain rfl := Sum.inr.inj (hj.symm.trans hj')
    rw [he]
    exact List.mem_singleton_self _

include hcross hfree in
/-- Each of these arcs is listed once. -/
lemma nodup_arcs_onInnerEdges : (onInnerEdges T).arcs.Nodup := by
  have hnil : List.finRange T.numFreeCircles = [] := by simp [hfree]
  simp only [arcs, hnil, List.flatMap_nil, List.append_nil]
  refine List.nodup_flatMap.2 ⟨fun x _ => ?_, nodup_edgeList.imp fun {x x'} hne => ?_⟩
  · obtain ⟨i, j, -, -, he⟩ := edgeArcs_onInnerEdges hcross x
    simp [he]
  · obtain ⟨i, j, hi, -, he⟩ := edgeArcs_onInnerEdges hcross x
    obtain ⟨i', j', hi', -, he'⟩ := edgeArcs_onInnerEdges hcross x'
    show List.Disjoint _ _
    rw [he, he']
    simp only [List.disjoint_singleton, List.mem_singleton, Prod.mk.injEq, not_and]
    intro _ h
    have e : i = i' := X_injective (C_injective _ _ h.symm)
    exact hne (Subtype.ext (hi.trans (e ▸ hi'.symm)))

end Canon.LinkHomology.KhovanovRozansky.Marking
