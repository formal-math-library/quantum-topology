import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ConsecutivePairs
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkInsertion

/-!
# One mark more on an edge or on a marked circle

The new mark is the last one on its edge or circle; its neighbour is the point before it, or, if
the edge leaves a crossing with no mark on it, its end on the boundary.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D)

/-- The marking with one mark more on the edge `x`. -/
def addEdgeMark (x : DiagramEdge D) : Marking D where
  edgeMarks z := μ.edgeMarks z + if z = x then 1 else 0
  circleMarks := μ.circleMarks
  edgeMarks_pos z y y' h h' := Nat.add_pos_left (μ.edgeMarks_pos z y y' h h') _

/-- The marking with one mark more on the free circle `f`. -/
def addCircleMark (f : Fin D.numFreeCircles) : Marking D where
  edgeMarks := μ.edgeMarks
  circleMarks g := μ.circleMarks g + if g = f then 1 else 0
  edgeMarks_pos := μ.edgeMarks_pos

/-- Splitting `List.flatMap` at one member that occurs once. -/
lemma exists_flatMap_split {α β γ : Type*} {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    (g : α → List β) (g' : α → List γ) (F : β → γ) (h : ∀ z ≠ a, (g z).map F = g' z) :
    ∃ u v, l.flatMap g = u ++ g a ++ v ∧ l.flatMap g' = u.map F ++ g' a ++ v.map F := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hne : ∀ z, z ∈ l₁ ∨ z ∈ l₂ → z ≠ a := by
    rintro z hz rfl
    simp only [List.nodup_append, List.nodup_cons] at hl
    rcases hz with hz | hz
    · exact hl.2.2 z hz z List.mem_cons_self rfl
    · exact hl.2.1.1 hz
  have hmap : ∀ m : List α, (∀ z ∈ m, z ≠ a) → (m.flatMap g).map F = m.flatMap g' := fun m hm => by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun z hz => h z (hm z hz)
  refine ⟨l₁.flatMap g, l₂.flatMap g, by simp [List.flatMap_append], ?_⟩
  rw [hmap l₁ fun z hz => hne z (Or.inl hz), hmap l₂ fun z hz => hne z (Or.inr hz)]
  simp [List.flatMap_append]

/-- A family of finite sets with one member more at `a` is the family and that member. -/
lemma bijective_elim_sigma {ι : Type*} [DecidableEq ι] (g : ι → ℕ) (a : ι) :
    Function.Bijective fun o : Option (Σ i, Fin (g i)) => o.elim
      (⟨a, ⟨g a, by simp⟩⟩ : Σ i, Fin (g i + if i = a then 1 else 0))
      fun i => ⟨i.1, i.2.castLE (Nat.le_add_right _ _)⟩ := by
  constructor
  · rintro (_ | ⟨i, k⟩) (_ | ⟨j, l⟩) h
    · rfl
    · obtain rfl : a = j := congrArg Sigma.fst h
      exact absurd (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) l.2.ne'
    · obtain rfl : i = a := congrArg Sigma.fst h
      exact absurd (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) k.2.ne
    · obtain rfl : i = j := congrArg Sigma.fst h
      have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      obtain rfl : k = l := Fin.ext hv
      rfl
  · rintro ⟨i, k⟩
    by_cases hk : (k : ℕ) < g i
    · exact ⟨some ⟨i, ⟨k, hk⟩⟩, rfl⟩
    · have hk' := k.2
      obtain rfl : i = a := by
        by_contra hi
        simp [hi] at hk'
        omega
      simp at hk'
      exact ⟨none, congrArg (Sigma.mk i) (Fin.ext (by simp; omega))⟩

/-- A new member of a set is a new member of its union with another. -/
lemma bijective_elim_inl {α β γ : Type*} {x : α} {e : β → α}
    (h : Function.Bijective fun o : Option β => o.elim x e) :
    Function.Bijective fun o : Option (β ⊕ γ) => o.elim (Sum.inl x) (Sum.map e id) := by
  constructor
  · rintro (_ | u | u) (_ | v | v) huv <;>
      simp only [Option.elim, Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at huv
    · rfl
    · exact absurd (h.1 (a₁ := none) (a₂ := some v) huv) (by simp)
    · exact absurd (h.1 (a₁ := some u) (a₂ := none) huv) (by simp)
    · obtain rfl : u = v := Option.some_injective _ (h.1 (a₁ := some u) (a₂ := some v) huv)
      rfl
    · rw [huv]
  · rintro (u | u)
    · obtain ⟨_ | v, rfl⟩ := h.2 u
      exacts [⟨none, rfl⟩, ⟨some (.inl v), rfl⟩]
    · exact ⟨some (.inr u), rfl⟩

section Edge

variable (x : DiagramEdge D)

/-- The marks of `μ` among those with one more on an edge. -/
def edgeMarkEmbedding : μ.InternalMark → (μ.addEdgeMark x).InternalMark :=
  Sum.map (fun i => ⟨i.1, i.2.castLE (Nat.le_add_right _ _)⟩) id

/-- The new mark on the edge `x`. -/
def newEdgeMark : (μ.addEdgeMark x).InternalMark :=
  .inl ⟨x, ⟨μ.edgeMarks x, by simp [addEdgeMark]⟩⟩

lemma bijective_edgeMark :
    Function.Bijective fun o : Option μ.InternalMark =>
      o.elim (μ.newEdgeMark x) (μ.edgeMarkEmbedding x) :=
  bijective_elim_inl (bijective_elim_sigma μ.edgeMarks x)

/-- The marks with one more on the edge `x` are those of `μ` and the new one. -/
def edgeMarkEquiv : Option μ.InternalMark ≃ (μ.addEdgeMark x).InternalMark :=
  Equiv.ofBijective _ (μ.bijective_edgeMark x)

/-- The points along the edge `x` up to its last mark. -/
def pointsBefore : List μ.Ring :=
  μ.endPoint x.1 ++ List.ofFn fun k => X (.inl ⟨x, k⟩)

lemma edgePoints_eq : μ.edgePoints x = μ.pointsBefore x ++ μ.endPoint (D.edge x.1) := rfl

/-- The neighbour of the new mark. -/
def neighbourPoint : μ.Ring :=
  if h : μ.pointsBefore x ≠ [] then (μ.pointsBefore x).getLast h
  else (μ.endPoint (D.edge x.1)).head fun h' => μ.edgePoints_ne_nil x (by
    rw [edgePoints_eq, not_not.1 h, h']; rfl)

lemma hasTotalDegree_neighbourPoint : HasTotalDegree (μ.neighbourPoint x) 2 := by
  refine μ.hasTotalDegree_of_mem_edgePoints (x := x) ?_
  rw [edgePoints_eq, List.mem_append, neighbourPoint]
  split
  · exact Or.inl (List.getLast_mem _)
  · exact Or.inr (List.head_mem _)

/-- Substitution of the neighbour for the new mark. -/
abbrev edgeSubstitution : (μ.addEdgeMark x).Ring →ₐ[MvPolynomial (Fin b) ℚ] μ.Ring :=
  substitution (μ.edgeMarkEquiv x) (μ.neighbourPoint x)

lemma edgeSubstitution_old (i : μ.InternalMark) :
    μ.edgeSubstitution x (X (μ.edgeMarkEmbedding x i)) = X i :=
  substitution_X_some (μ.edgeMarkEquiv x) (μ.neighbourPoint x) i

lemma edgeSubstitution_new :
    μ.edgeSubstitution x (X (μ.newEdgeMark x)) = μ.neighbourPoint x :=
  substitution_X_none (μ.edgeMarkEquiv x) (μ.neighbourPoint x)

lemma map_endPoint (y : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    ((μ.addEdgeMark x).endPoint y).map (μ.edgeSubstitution x) = μ.endPoint y := by
  cases y with
  | inl y => rfl
  | inr i => simp [endPoint, edgeSubstitution, substitution]

lemma map_edgePoints_of_ne {z : DiagramEdge D} (hz : z ≠ x) :
    ((μ.addEdgeMark x).edgePoints z).map (μ.edgeSubstitution x) = μ.edgePoints z := by
  have hn : (μ.addEdgeMark x).edgeMarks z = μ.edgeMarks z := by simp [addEdgeMark, hz]
  simp only [edgePoints, List.map_append, map_endPoint]
  congr 2
  refine List.ext_getElem (by simp [hn]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn]
  exact μ.edgeSubstitution_old x (.inl ⟨z, ⟨i, by simpa using h₂⟩⟩)

/-- The points along `x` up to its last old mark, with one mark more. -/
def oldPointsBefore : List (μ.addEdgeMark x).Ring :=
  (μ.addEdgeMark x).endPoint x.1 ++
    List.ofFn fun k : Fin (μ.edgeMarks x) => X (μ.edgeMarkEmbedding x (.inl ⟨x, k⟩))

lemma addEdgeMark_edgePoints :
    (μ.addEdgeMark x).edgePoints x = μ.oldPointsBefore x ++
      X (μ.newEdgeMark x) :: (μ.addEdgeMark x).endPoint (D.edge x.1) := by
  have hn : (μ.addEdgeMark x).edgeMarks x = μ.edgeMarks x + 1 := by simp [addEdgeMark]
  rw [edgePoints, oldPointsBefore, List.append_assoc, List.append_assoc]
  congr 1
  rw [show (X (μ.newEdgeMark x) :: (μ.addEdgeMark x).endPoint (D.edge x.1)) =
    [X (μ.newEdgeMark x)] ++ (μ.addEdgeMark x).endPoint (D.edge x.1) from rfl, ← List.append_assoc]
  congr 1
  refine List.ext_getElem (by simp [hn]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  rw [List.length_ofFn, hn] at h₁
  rcases Nat.lt_succ_iff_lt_or_eq.1 h₁ with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simp)]
    simp [newEdgeMark]

lemma map_oldPointsBefore :
    (μ.oldPointsBefore x).map (μ.edgeSubstitution x) = μ.pointsBefore x := by
  rw [oldPointsBefore, pointsBefore, List.map_append, map_endPoint, List.map_ofFn]
  exact congrArg _ (congrArg List.ofFn (funext fun k => μ.edgeSubstitution_old x (.inl ⟨x, k⟩)))

lemma head?_map_edgePoints (z : DiagramEdge D) :
    (((μ.addEdgeMark x).edgePoints z).map (μ.edgeSubstitution x)).head? =
      (μ.edgePoints z).head? := by
  by_cases hz : z = x
  · subst hz
    rw [addEdgeMark_edgePoints, List.map_append, List.map_cons, map_endPoint, map_oldPointsBefore,
      edgeSubstitution_new, edgePoints_eq, List.head?_append, List.head?_append, neighbourPoint]
    by_cases h : μ.pointsBefore z = []
    · simpa [h] using (List.head?_eq_some_head _).symm
    · simp [h, List.head?_eq_some_head]
  · rw [μ.map_edgePoints_of_ne x hz]

lemma getLast?_map_edgePoints (z : DiagramEdge D) :
    (((μ.addEdgeMark x).edgePoints z).map (μ.edgeSubstitution x)).getLast? =
      (μ.edgePoints z).getLast? := by
  by_cases hz : z = x
  · subst hz
    rw [addEdgeMark_edgePoints, List.map_append, List.map_cons, map_endPoint, map_oldPointsBefore,
      edgeSubstitution_new, edgePoints_eq, List.getLast?_append, List.getLast?_append,
      neighbourPoint]
    by_cases hE : μ.endPoint (D.edge z.1) = []
    · have h : μ.pointsBefore z ≠ [] := fun h =>
        μ.edgePoints_ne_nil z (by simp [edgePoints_eq, h, hE])
      simp [dif_pos h, hE, List.getLast?_eq_some_getLast h]
    · simp [List.getLast?_eq_some_getLast hE, List.getLast?_eq_some_getLast, List.getLast_cons hE]
  · rw [μ.map_edgePoints_of_ne x hz]

lemma slotVariable_addEdgeMark (y : Fin D.numCrossings × Fin 4) :
    μ.edgeSubstitution x ((μ.addEdgeMark x).slotVariable y) = μ.slotVariable y := by
  unfold slotVariable
  by_cases h : isSource D (.inl y) = true
  · rw [dif_pos h, dif_pos h]
    refine Option.some.inj ?_
    rw [← List.head?_eq_some_head, ← μ.head?_map_edgePoints x, List.head?_map,
      List.head?_eq_some_head]
    rfl
  · rw [dif_neg h, dif_neg h]
    refine Option.some.inj ?_
    rw [← List.getLast?_eq_some_getLast, ← μ.getLast?_map_edgePoints x, List.getLast?_map,
      List.getLast?_eq_some_getLast]
    rfl

lemma cornerVariable_addEdgeMark (c : Fin D.numCrossings) (k : Fin 4) :
    μ.edgeSubstitution x ((μ.addEdgeMark x).cornerVariable c k) = μ.cornerVariable c k :=
  μ.slotVariable_addEdgeMark x _

lemma exists_edgeArcs_split :
    ∃ u q v, (μ.addEdgeMark x).edgeArcs x = u ++ q :: v ∧
      (u ++ v).map (Prod.map (μ.edgeSubstitution x) (μ.edgeSubstitution x)) = μ.edgeArcs x ∧
      (q.1 - q.2 = exclusionForm (μ.edgeMarkEquiv x) (μ.neighbourPoint x) ∨
        q.1 - q.2 = -exclusionForm (μ.edgeMarkEquiv x) (μ.neighbourPoint x)) := by
  have hend : ∀ y, ∀ p ∈ (μ.addEdgeMark x).endPoint y,
      rename (fun i => μ.edgeMarkEquiv x (some i)) (μ.edgeSubstitution x p) = p := by
    rintro (y | i) p hp
    · simp [endPoint] at hp
    · simp only [endPoint, Sum.elim_inr, List.mem_singleton] at hp
      subst hp
      simp [edgeSubstitution, substitution]
  rw [edgeArcs, edgeArcs, addEdgeMark_edgePoints]
  by_cases h : μ.oldPointsBefore x = []
  · obtain ⟨e, E, hE⟩ : ∃ e E, (μ.addEdgeMark x).endPoint (D.edge x.1) = e :: E := by
      cases hE : (μ.addEdgeMark x).endPoint (D.edge x.1) with
      | nil =>
        refine absurd ?_ (μ.edgePoints_ne_nil x)
        rw [edgePoints_eq, ← map_oldPointsBefore, ← μ.map_endPoint x, h, hE]
        rfl
      | cons e E => exact ⟨e, E, rfl⟩
    have hnb : μ.neighbourPoint x = μ.edgeSubstitution x e := by
      rw [neighbourPoint, dif_neg (by simp [← map_oldPointsBefore, h])]
      simp [← μ.map_endPoint x, hE]
    refine ⟨[], (e, X (μ.newEdgeMark x)), consecutivePairs (e :: E), ?_, ?_, Or.inr ?_⟩
    · rw [h, hE]
      rfl
    · rw [List.nil_append, map_consecutivePairs, edgePoints_eq, ← map_oldPointsBefore,
        ← μ.map_endPoint x, h, hE]
      rfl
    · have he := hend _ e (by rw [hE]; exact List.mem_cons_self)
      rw [exclusionForm, hnb, he, neg_sub]
      rfl
  · have hS : μ.pointsBefore x ≠ [] := by simpa [← map_oldPointsBefore] using h
    have hnb : μ.neighbourPoint x = μ.edgeSubstitution x ((μ.oldPointsBefore x).getLast h) := by
      rw [neighbourPoint, dif_pos hS]
      simp [← map_oldPointsBefore, List.getLast_map]
    refine ⟨consecutivePairs (μ.oldPointsBefore x),
      (X (μ.newEdgeMark x), (μ.oldPointsBefore x).getLast h),
      consecutivePairs (X (μ.newEdgeMark x) :: (μ.addEdgeMark x).endPoint (D.edge x.1)),
      consecutivePairs_insert _ _ h _, ?_, Or.inl ?_⟩
    · rw [List.map_append, map_consecutivePairs, map_consecutivePairs, List.map_cons,
        edgeSubstitution_new, map_endPoint, map_oldPointsBefore]
      refine Eq.trans ?_ (consecutivePairs_append _ _ hS).symm
      simp [neighbourPoint, hS]
    · have hlast : rename (fun i => μ.edgeMarkEquiv x (some i))
          (μ.edgeSubstitution x ((μ.oldPointsBefore x).getLast h)) =
            (μ.oldPointsBefore x).getLast h := by
        have hmem := List.getLast_mem h
        simp only [oldPointsBefore, List.mem_append, List.mem_ofFn] at hmem
        rcases hmem with hp | ⟨k, hk⟩
        · exact hend _ _ hp
        · simp only [oldPointsBefore]
          rw [← hk, edgeSubstitution_old, rename_X]
          rfl
      rw [exclusionForm, hnb, hlast]
      rfl

/-- One mark more on an edge. -/
theorem nonempty_insertion_addEdgeMark : Nonempty (Insertion (μ.addEdgeMark x) μ) := by
  obtain ⟨u, q, v, hq, hmap, hform⟩ := μ.exists_edgeArcs_split x
  obtain ⟨U, V, hU, hV⟩ := exists_flatMap_split nodup_edgeList (mem_edgeList x)
    (μ.addEdgeMark x).edgeArcs μ.edgeArcs
    (Prod.map (μ.edgeSubstitution x) (μ.edgeSubstitution x)) fun z hz => by
      rw [edgeArcs, edgeArcs, ← μ.map_edgePoints_of_ne x hz]
      exact map_consecutivePairs _ _
  have hcirc : ∀ f, ((μ.addEdgeMark x).circleArcs f).map
      (Prod.map (μ.edgeSubstitution x) (μ.edgeSubstitution x)) = μ.circleArcs f := fun f => by
    have hpts : ((μ.addEdgeMark x).circlePoints f).map (μ.edgeSubstitution x) =
        μ.circlePoints f := by
      refine List.ext_getElem (by simp [circlePoints]; rfl) fun i h₁ h₂ => ?_
      simp only [circlePoints, List.getElem_map, List.getElem_ofFn]
      exact μ.edgeSubstitution_old x (.inr ⟨f, _⟩)
    rw [circleArcs, circleArcs, ← hpts, ← List.map_rotate, List.zip_map]
  refine ⟨{
    mark := μ.edgeMarkEquiv x
    value := μ.neighbourPoint x
    hasTotalDegree_value := μ.hasTotalDegree_neighbourPoint x
    circle := Equiv.refl _
    before := U ++ u
    removed := q
    after := v ++ V ++ (List.finRange D.numFreeCircles).flatMap (μ.addEdgeMark x).circleArcs
    arcs_eq := by simp [arcs, hU, hq]
    removed_eq := hform
    cornerVariable_eq := μ.cornerVariable_addEdgeMark x
    arcs_map := ?_ }⟩
  rw [arcs, hV, ← hmap]
  simp only [List.map_append, List.map_flatMap, hcirc, List.append_assoc]

end Edge

end Canon.LinkHomology.KhovanovRozansky.Marking
