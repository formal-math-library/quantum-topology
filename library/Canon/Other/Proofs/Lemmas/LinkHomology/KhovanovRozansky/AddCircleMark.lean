import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AddMark

/-!
# One mark more on a marked circle

The new mark is the last one on the circle and is excluded along the arc from the mark before it.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (f : Fin D.numFreeCircles)

/-- The marks of `μ` among those with one more on a circle. -/
def circleMarkEmbedding : μ.InternalMark → (μ.addCircleMark f).InternalMark :=
  Sum.map id (fun i => ⟨i.1, i.2.castLE (Nat.le_add_right _ _)⟩)

/-- The new mark on the circle `f`. -/
def newCircleMark : (μ.addCircleMark f).InternalMark :=
  .inr ⟨f, ⟨μ.circleMarks f, by simp [addCircleMark]⟩⟩

lemma bijective_circleMark :
    Function.Bijective fun o : Option μ.InternalMark =>
      o.elim (μ.newCircleMark f) (μ.circleMarkEmbedding f) := by
  refine (Function.Bijective.of_comp_iff' (Equiv.sumComm _ _).bijective _).1 ?_
  refine (Function.Bijective.of_comp_iff _ (Equiv.optionCongr (Equiv.sumComm _ _)).bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun o => ?_)).mpr
    (bijective_elim_inl (γ := Σ z : DiagramEdge D, Fin (μ.edgeMarks z))
      (bijective_elim_sigma μ.circleMarks f))
  rcases o with _ | (_ | _) <;> rfl

/-- The marks with one more on the circle `f` are those of `μ` and the new one. -/
def circleMarkEquiv : Option μ.InternalMark ≃ (μ.addCircleMark f).InternalMark :=
  Equiv.ofBijective _ (μ.bijective_circleMark f)

variable (hf : 0 < μ.circleMarks f)

/-- The last old mark of the circle. -/
abbrev lastCircleMark : μ.InternalMark := .inr ⟨f, ⟨μ.circleMarks f - 1, by omega⟩⟩

/-- Substitution of the last old mark for the new one. -/
abbrev circleSubstitution : (μ.addCircleMark f).Ring →ₐ[MvPolynomial (Fin b) ℚ] μ.Ring :=
  substitution (μ.circleMarkEquiv f) (X (μ.lastCircleMark f hf))

lemma circleSubstitution_old (i : μ.InternalMark) :
    μ.circleSubstitution f hf (X (μ.circleMarkEmbedding f i)) = X i :=
  substitution_X_some (μ.circleMarkEquiv f) _ i

lemma circleSubstitution_new :
    μ.circleSubstitution f hf (X (μ.newCircleMark f)) = X (μ.lastCircleMark f hf) :=
  substitution_X_none (μ.circleMarkEquiv f) _

lemma map_edgePoints_addCircleMark (z : DiagramEdge D) :
    ((μ.addCircleMark f).edgePoints z).map (μ.circleSubstitution f hf) = μ.edgePoints z := by
  have hend : ∀ y, ((μ.addCircleMark f).endPoint y).map (μ.circleSubstitution f hf) =
      μ.endPoint y := by
    rintro (y | i)
    · rfl
    · simp [endPoint, circleSubstitution, substitution]
  simp only [edgePoints, List.map_append, hend, List.map_ofFn]
  exact congrArg (· ++ _) (congrArg _ (congrArg List.ofFn
    (funext fun k => μ.circleSubstitution_old f hf (.inl ⟨z, k⟩))))

lemma slotVariable_addCircleMark (y : Fin D.numCrossings × Fin 4) :
    μ.circleSubstitution f hf ((μ.addCircleMark f).slotVariable y) = μ.slotVariable y := by
  unfold slotVariable
  by_cases h : isSource D (.inl y) = true
  · rw [dif_pos h, dif_pos h]
    refine Option.some.inj ?_
    rw [← List.head?_eq_some_head, ← μ.map_edgePoints_addCircleMark f hf, List.head?_map,
      List.head?_eq_some_head]
    rfl
  · rw [dif_neg h, dif_neg h]
    refine Option.some.inj ?_
    rw [← List.getLast?_eq_some_getLast, ← μ.map_edgePoints_addCircleMark f hf, List.getLast?_map,
      List.getLast?_eq_some_getLast]
    rfl

lemma cornerVariable_addCircleMark (c : Fin D.numCrossings) (k : Fin 4) :
    μ.circleSubstitution f hf ((μ.addCircleMark f).cornerVariable c k) =
      μ.cornerVariable c k :=
  μ.slotVariable_addCircleMark f hf _

lemma exists_circleArcs_split :
    ∃ u q v, (μ.addCircleMark f).circleArcs f = u ++ q :: v ∧
      (u ++ v).map (Prod.map (μ.circleSubstitution f hf) (μ.circleSubstitution f hf)) =
        μ.circleArcs f ∧
      q.1 - q.2 = exclusionForm (μ.circleMarkEquiv f) (X (μ.lastCircleMark f hf)) := by
  set old : List (μ.addCircleMark f).Ring :=
    List.ofFn fun k : Fin (μ.circleMarks f) => X (μ.circleMarkEmbedding f (.inr ⟨f, k⟩)) with hold
  have hne : old ≠ [] := by simp [hold, hf.ne']
  have hn : (μ.addCircleMark f).circleMarks f = μ.circleMarks f + 1 := by simp [addCircleMark]
  have hpts : (μ.addCircleMark f).circlePoints f = old ++ [X (μ.newCircleMark f)] := by
    refine List.ext_getElem (by simp [circlePoints, hold, hn]) fun i h₁ h₂ => ?_
    simp only [circlePoints, List.getElem_ofFn]
    simp only [circlePoints, List.length_ofFn, hn] at h₁
    rcases Nat.lt_succ_iff_lt_or_eq.1 h₁ with hi | rfl
    · rw [List.getElem_append_left (by simpa [hold] using hi)]
      simp only [hold, List.getElem_ofFn]
      rfl
    · rw [List.getElem_append_right (by simp [hold])]
      simp [newCircleMark, hold]
  have hmap : old.map (μ.circleSubstitution f hf) = μ.circlePoints f := by
    rw [hold, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => μ.circleSubstitution_old f hf (.inr ⟨f, k⟩))
  have hlast : old.getLast hne = X (μ.circleMarkEmbedding f (μ.lastCircleMark f hf)) := by
    simp [hold, List.getLast_ofFn, lastCircleMark]
  have htake : (old ++ [X (μ.newCircleMark f)]).take 1 = old.take 1 :=
    List.take_append_of_le_length (List.length_pos_iff.2 hne)
  refine ⟨consecutivePairs old, (X (μ.newCircleMark f), old.getLast hne),
    consecutivePairs (X (μ.newCircleMark f) :: old.take 1), ?_, ?_, ?_⟩
  · rw [circleArcs, hpts, zip_rotate_one_eq_consecutivePairs, htake, List.append_assoc,
      List.singleton_append, consecutivePairs_insert]
  · have hne' : μ.circlePoints f ≠ [] := by simp [circlePoints, hf.ne']
    have hl : (μ.circlePoints f).getLast hne' = X (μ.lastCircleMark f hf) := by
      simp [circlePoints, List.getLast_ofFn, lastCircleMark]
    rw [List.map_append, map_consecutivePairs, map_consecutivePairs, List.map_cons,
      circleSubstitution_new, ← hl, List.map_take, hmap, circleArcs,
      zip_rotate_one_eq_consecutivePairs, consecutivePairs_append _ _ hne']
  · rw [hlast, exclusionForm, rename_X]
    rfl

/-- One mark more on a circle that has one. -/
theorem nonempty_insertion_addCircleMark (hf : 0 < μ.circleMarks f) :
    Nonempty (Insertion (μ.addCircleMark f) μ) := by
  obtain ⟨u, q, v, hq, hmap, hform⟩ := μ.exists_circleArcs_split f hf
  obtain ⟨U, V, hU, hV⟩ := exists_flatMap_split (List.nodup_finRange _) (List.mem_finRange f)
    (μ.addCircleMark f).circleArcs μ.circleArcs
    (Prod.map (μ.circleSubstitution f hf) (μ.circleSubstitution f hf)) fun g hg => by
      have hn : (μ.addCircleMark f).circleMarks g = μ.circleMarks g := by simp [addCircleMark, hg]
      have hpts : ((μ.addCircleMark f).circlePoints g).map (μ.circleSubstitution f hf) =
          μ.circlePoints g := by
        refine List.ext_getElem (by simp [circlePoints, hn]) fun i h₁ h₂ => ?_
        simp only [circlePoints, List.getElem_map, List.getElem_ofFn]
        exact μ.circleSubstitution_old f hf (.inr ⟨g, ⟨i, by simpa [circlePoints] using h₂⟩⟩)
      rw [circleArcs, circleArcs, ← hpts, ← List.map_rotate, List.zip_map]
  have hedge : ∀ z, ((μ.addCircleMark f).edgeArcs z).map
      (Prod.map (μ.circleSubstitution f hf) (μ.circleSubstitution f hf)) = μ.edgeArcs z :=
    fun z => by
    rw [edgeArcs, edgeArcs, ← μ.map_edgePoints_addCircleMark f hf z]
    exact map_consecutivePairs _ _
  refine ⟨{
    mark := μ.circleMarkEquiv f
    value := X (μ.lastCircleMark f hf)
    hasTotalDegree_value := hasTotalDegree_X _
    circle := Equiv.subtypeEquivRight fun g => by
      by_cases hg : g = f
      · subst hg; simp [addCircleMark]; omega
      · simp [addCircleMark, hg]
    before := (edgeList D).flatMap (μ.addCircleMark f).edgeArcs ++ (U ++ u)
    removed := q
    after := v ++ V
    arcs_eq := by simp [arcs, hU, hq]
    removed_eq := Or.inl hform
    cornerVariable_eq := μ.cornerVariable_addCircleMark f hf
    arcs_map := ?_ }⟩
  rw [arcs, hV, ← hmap]
  simp only [List.map_append, List.map_flatMap, hedge, List.append_assoc]

end Canon.LinkHomology.KhovanovRozansky.Marking
