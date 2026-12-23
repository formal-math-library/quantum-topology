import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Relabelling

/-!
# Isomorphic codes have isomorphic complexes

An isomorphism of codes carries the marks of one diagram to marks of the other, and the two marked
diagrams differ by a relabelling. So every complex of the first is one of the second.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MvPolynomial

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- An isomorphism of codes as a bijection of places and of free circles. -/
structure CodeMatch (D D' : VirtualTangleDiagram b) where
  /-- The crossings. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- The free circles. -/
  circle : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles
  isPositive_crossing : ∀ c, D'.isPositive (crossing c) = D.isPositive c
  isInward_eq : D.isInward = D'.isInward
  edge_eq : ∀ x, Sum.map (Prod.map crossing id) id (D.edge x) =
    D'.edge (Sum.map (Prod.map crossing id) id x)

namespace CodeMatch

variable (M : CodeMatch D D')

/-- The matching of the places. -/
def place : (Fin D.numCrossings × Fin 4) ⊕ Fin b ≃ (Fin D'.numCrossings × Fin 4) ⊕ Fin b :=
  Equiv.sumCongr (M.crossing.prodCongr (Equiv.refl _)) (Equiv.refl _)

lemma place_apply (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    M.place x = Sum.map (Prod.map M.crossing id) id x := by
  rcases x with ⟨c, k⟩ | i <;> rfl

lemma edge_place (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    D'.edge (M.place x) = M.place (D.edge x) := by
  rw [place_apply, place_apply, M.edge_eq]

lemma isSource_place (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    isSource D' (M.place x) = isSource D x := by
  rcases x with ⟨c, k⟩ | i
  · simp [place, isSource, M.isPositive_crossing]
  · simp [place, isSource, M.isInward_eq]

/-- The matching of the edges. -/
def diagramEdge : DiagramEdge D ≃ DiagramEdge D' :=
  M.place.subtypeEquiv fun x => by rw [M.isSource_place]

/-- The marks of `D` carried to `D'`. -/
def marking (μ : Marking D) : Marking D' where
  edgeMarks x := μ.edgeMarks (M.diagramEdge.symm x)
  circleMarks f := μ.circleMarks (M.circle.symm f)
  edgeMarks_pos x y z hy hz := by
    obtain ⟨x, rfl⟩ := M.diagramEdge.surjective x
    rw [Equiv.symm_apply_apply]
    change M.place x.1 = Sum.inl y at hy
    change D'.edge (M.place x.1) = Sum.inl z at hz
    rw [M.edge_place] at hz
    refine μ.edgeMarks_pos x (M.crossing.symm y.1, y.2) (M.crossing.symm z.1, z.2) ?_ ?_
    · exact M.place.injective (hy.trans (by simp [place]))
    · exact M.place.injective (hz.trans (by simp [place]))

variable (μ : Marking D)

lemma edgeMarks_marking (x : DiagramEdge D) :
    (M.marking μ).edgeMarks (M.diagramEdge x) = μ.edgeMarks x :=
  congrArg μ.edgeMarks (M.diagramEdge.symm_apply_apply x)

lemma circleMarks_marking (f : Fin D.numFreeCircles) :
    (M.marking μ).circleMarks (M.circle f) = μ.circleMarks f :=
  congrArg μ.circleMarks (M.circle.symm_apply_apply f)

/-- The matching of the marks. -/
def mark : μ.InternalMark ≃ (M.marking μ).InternalMark :=
  Equiv.sumCongr (Equiv.sigmaCongr M.diagramEdge fun x => finCongr (M.edgeMarks_marking μ x).symm)
    (Equiv.sigmaCongr M.circle fun f => finCongr (M.circleMarks_marking μ f).symm)

lemma mark_inl (x : DiagramEdge D) (k : Fin (μ.edgeMarks x)) :
    M.mark μ (.inl ⟨x, k⟩) =
      .inl ⟨M.diagramEdge x, finCongr (M.edgeMarks_marking μ x).symm k⟩ :=
  rfl

lemma mark_inr (f : Fin D.numFreeCircles) (k : Fin (μ.circleMarks f)) :
    M.mark μ (.inr ⟨f, k⟩) =
      .inr ⟨M.circle f, finCongr (M.circleMarks_marking μ f).symm k⟩ :=
  rfl

lemma endPoint_place (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (M.marking μ).endPoint (M.place x) = (μ.endPoint x).map (rename (M.mark μ)) := by
  rcases x with ⟨c, k⟩ | i
  · rfl
  · simp [place, endPoint]

lemma edgePoints_marking (x : DiagramEdge D) :
    (M.marking μ).edgePoints (M.diagramEdge x) = (μ.edgePoints x).map (rename (M.mark μ)) := by
  have h : (M.diagramEdge x).1 = M.place x.1 := rfl
  simp only [edgePoints, List.map_append, h, M.endPoint_place, M.edge_place]
  congr 2
  rw [List.map_ofFn, List.ofFn_congr (M.edgeMarks_marking μ x)]
  exact congrArg List.ofFn (funext fun k => by simp [mark_inl])

lemma circlePoints_marking (f : Fin D.numFreeCircles) :
    (M.marking μ).circlePoints (M.circle f) = (μ.circlePoints f).map (rename (M.mark μ)) := by
  simp only [circlePoints]
  rw [List.map_ofFn, List.ofFn_congr (M.circleMarks_marking μ f)]
  exact congrArg List.ofFn (funext fun k => by simp [mark_inr])

lemma slotVariable_marking (c : Fin D.numCrossings) (k : Fin 4) :
    (M.marking μ).slotVariable (M.crossing c, k) = rename (M.mark μ) (μ.slotVariable (c, k)) := by
  have hs : isSource D' (.inl (M.crossing c, k)) = isSource D (.inl (c, k)) :=
    M.isSource_place (.inl (c, k))
  by_cases h : isSource D (.inl (c, k)) = true
  · rw [slotVariable, slotVariable, dif_pos (hs.trans h), dif_pos h]
    have e : (⟨.inl (M.crossing c, k), hs.trans h⟩ : DiagramEdge D') =
        M.diagramEdge ⟨.inl (c, k), h⟩ := rfl
    simp only [e, M.edgePoints_marking, List.head_map]
  · have h' : ¬ isSource D' (.inl (M.crossing c, k)) = true := by rwa [hs]
    rw [slotVariable, slotVariable, dif_neg h', dif_neg h]
    have e : (⟨D'.edge (.inl (M.crossing c, k)), by rw [isSource_edge]; simpa using h'⟩ :
        DiagramEdge D') = M.diagramEdge ⟨D.edge (.inl (c, k)), by
          rw [isSource_edge]; simpa using h⟩ :=
      Subtype.ext (M.edge_place (.inl (c, k)))
    simp only [e, M.edgePoints_marking, List.getLast_map]

lemma arcs_perm_marking :
    (μ.arcs.map (Prod.map (rename (M.mark μ)) (rename (M.mark μ)))).Perm (M.marking μ).arcs := by
  rw [arcs, arcs, List.map_append, List.map_flatMap, List.map_flatMap]
  refine List.Perm.append ?_ ?_
  · have hperm : ((edgeList D).map M.diagramEdge).Perm (edgeList D') :=
      (List.perm_ext_iff_of_nodup (nodup_edgeList.map M.diagramEdge.injective) nodup_edgeList).2
        fun y => ⟨fun _ => mem_edgeList y,
          fun _ => List.mem_map.2 ⟨M.diagramEdge.symm y, mem_edgeList _, by simp⟩⟩
    refine List.Perm.trans ?_ (hperm.flatMap_right _)
    rw [List.flatMap_map]
    refine List.Perm.of_eq (congrArg (List.flatMap · (edgeList D)) (funext fun x => ?_))
    simp only [edgeArcs, M.edgePoints_marking, ← List.map_tail, List.zip_map]
  · have hperm : ((List.finRange D.numFreeCircles).map M.circle).Perm
        (List.finRange D'.numFreeCircles) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map M.circle.injective)
        (List.nodup_finRange _)).2
        fun y => ⟨fun _ => List.mem_finRange y,
          fun _ => List.mem_map.2 ⟨M.circle.symm y, List.mem_finRange _, by simp⟩⟩
    refine List.Perm.trans ?_ (hperm.flatMap_right _)
    rw [List.flatMap_map]
    refine List.Perm.of_eq (congrArg (List.flatMap · (List.finRange _)) (funext fun f => ?_))
    simp only [circleArcs, M.circlePoints_marking, ← List.map_rotate, List.zip_map]

/-- The relabelling that an isomorphism of codes gives. -/
def relabelling : Relabelling μ (M.marking μ) where
  crossing := M.crossing
  mark := M.mark μ
  circle := M.circle.subtypeEquiv fun f => by rw [M.circleMarks_marking]
  isPositive_crossing := M.isPositive_crossing
  cornerVariable_crossing c k := by
    rw [cornerVariable, cornerVariable, M.isPositive_crossing, M.slotVariable_marking]
  arcs_perm := M.arcs_perm_marking μ

end CodeMatch

/-- Every marking of a code has a counterpart on an isomorphic code with an isomorphic complex. -/
theorem exists_tangleComplex_iso_of_isIso (h : D.IsIso D') (μ : Marking D) :
    ∃ μ' : Marking D', ∀ (n : ℕ) (ε : Fin b → Bool) (hε : D.isInward = ε)
      (hε' : D'.isInward = ε), Nonempty (μ.tangleComplex n hε ≅ μ'.tangleComplex n hε') := by
  obtain ⟨hf, hin, e, hpos, hedge⟩ := h
  let M : CodeMatch D D' := ⟨e, finCongr hf, hpos, hin, hedge⟩
  exact ⟨M.marking μ, fun n ε hε hε' => ⟨(M.relabelling μ).tangleComplexIso n hε hε'⟩⟩

end Canon.LinkHomology.KhovanovRozansky.Marking
