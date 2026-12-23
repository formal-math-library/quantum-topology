import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Replacement

/-!
# Every marking of a piece collapses onto the least

A marking of a code with boundary collapses onto another when its marks go onto marks of the other
or boundary points, keeping edges, circles and slots, and its arcs but one for each arc of the
other become loops. A marking with a mark on each free circle collapses onto the least one: the
marks of an edge at the boundary go onto its first end there, the others onto the mark of their
edge or circle.

## Main definitions

* `Marking.Collapse`.

## Main results

* `Marking.exists_collapse_minimal`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Marking

variable {b : ℕ} {T : VirtualTangleDiagram b}

/-- The point of `μ` that a mark or boundary point is. -/
def pointOf (μ : Marking T) : μ.InternalMark ⊕ Fin b → μ.Ring :=
  Sum.elim X fun j => C (X j)

/-- Setting each mark of `ν` equal to a mark of `μ` or a boundary point. -/
def collapsePoint (μ ν : Marking T) (π : ν.InternalMark → μ.InternalMark ⊕ Fin b) :
    ν.Ring →+* μ.Ring :=
  eval₂Hom C fun x => μ.pointOf (π x)

lemma collapsePoint_X (μ ν : Marking T) (π : ν.InternalMark → μ.InternalMark ⊕ Fin b)
    (x : ν.InternalMark) : collapsePoint μ ν π (X x) = μ.pointOf (π x) :=
  eval₂Hom_X' _ _ _

lemma collapsePoint_C (μ ν : Marking T) (π : ν.InternalMark → μ.InternalMark ⊕ Fin b)
    (r : MvPolynomial (Fin b) ℚ) : collapsePoint μ ν π (C r) = C r :=
  eval₂Hom_C _ _ _

/-- The marking `ν` collapses onto `μ`: its marks go onto marks of `μ` on the same edge or circle
or onto boundary points at the ends of their edge, and then each arc of `μ` is one of its arcs and
the others are loops. -/
structure Collapse (μ ν : Marking T) where
  /-- A mark of the coarser marking among those of the finer. -/
  mark : μ.InternalMark → ν.InternalMark
  /-- The mark or boundary point to which a mark is set equal. -/
  retract : ν.InternalMark → μ.InternalMark ⊕ Fin b
  retract_mark : ∀ m, retract (mark m) = .inl m
  line_retract : ∀ x, Sum.elim (fun m => μ.itemLine (.inr m) = ν.itemLine (.inr x))
    (fun j => ∃ e : DiagramEdge T,
      ν.itemLine (.inr x) = .inl e ∧ (e.1 = .inr j ∨ T.edge e.1 = .inr j)) (retract x)
  slotVariable_retract : ∀ y, collapsePoint μ ν retract (ν.slotVariable y) = μ.slotVariable y
  /-- The arc that becomes an arc of the coarser marking. -/
  arc : Fin μ.arcs.length → Fin ν.arcs.length
  injective_arc : Function.Injective arc
  arc_retract : ∀ j, Prod.map (collapsePoint μ ν retract) (collapsePoint μ ν retract)
    (ν.arcs.get (arc j)) = μ.arcs.get j
  arc_retract_of_notMem : ∀ j, j ∉ Set.range arc →
    collapsePoint μ ν retract (ν.arcs.get j).1 = collapsePoint μ ν retract (ν.arcs.get j).2

lemma collapsePoint_inl (μ : Marking T) : collapsePoint μ μ Sum.inl = RingHom.id μ.Ring :=
  MvPolynomial.ringHom_ext (fun r => collapsePoint_C _ _ _ r) fun x => collapsePoint_X _ _ _ x

/-- A marking collapses onto itself. -/
def Collapse.refl (μ : Marking T) : Collapse μ μ where
  mark := id
  retract := Sum.inl
  retract_mark _ := rfl
  line_retract _ := rfl
  slotVariable_retract _ := by rw [collapsePoint_inl]; rfl
  arc := id
  injective_arc := Function.injective_id
  arc_retract _ := by rw [collapsePoint_inl]; rfl
  arc_retract_of_notMem j h := absurd ⟨j, rfl⟩ h

/-- The arcs along a row of points of one value and a last one. -/
lemma zip_tail_replicate_append {α : Type*} (u v : α) : ∀ n : ℕ,
    (List.replicate (n + 1) u ++ [v]).tail.zip (List.replicate (n + 1) u ++ [v]) =
      List.replicate n (u, u) ++ [(v, u)]
  | 0 => rfl
  | n + 1 => by
    have h := zip_tail_replicate_append u v n
    simp only [List.replicate_succ, List.cons_append, List.tail_cons, List.zip_cons_cons] at h ⊢
    rw [h]

lemma edgeMarks_minimal (x : DiagramEdge T) :
    (Marking.minimal T).edgeMarks x = if x.1.isLeft && (T.edge x.1).isLeft then 1 else 0 :=
  rfl

/-- The first of two places that is a boundary point. -/
def boundaryEnd {α β : Type*} : ∀ z z' : α ⊕ β, ¬(z.isLeft && z'.isLeft) → β
  | .inr j, _, _ => j
  | .inl _, .inr j, _ => j
  | .inl _, .inl _, h => absurd rfl h

/-- The least marking's mark or boundary point for a mark. -/
def minimalPoint (ν : Marking T) : ν.InternalMark → (Marking.minimal T).InternalMark ⊕ Fin b
  | .inr p => .inl (.inr ⟨p.1, ⟨0, Nat.one_pos⟩⟩)
  | .inl p =>
    if h : p.1.1.isLeft && (T.edge p.1.1).isLeft then
      .inl (.inl ⟨p.1, ⟨0, by simp [edgeMarks_minimal, h]⟩⟩)
    else .inr (boundaryEnd p.1.1 (T.edge p.1.1) h)

variable (ν : Marking T)

/-- On an edge from a boundary point all marks go onto that point. -/
lemma minimalPoint_of_tail {x : DiagramEdge T} {j : Fin b} (h : x.1 = .inr j)
    (k : Fin (ν.edgeMarks x)) : minimalPoint ν (.inl ⟨x, k⟩) = .inr j := by
  have key : ∀ (z z' : (Fin T.numCrossings × Fin 4) ⊕ Fin b) hz,
      z = .inr j → boundaryEnd z z' hz = j := by
    rintro _ _ _ rfl
    rfl
  exact (dif_neg (by simp [h])).trans (congrArg _ (key _ _ _ h))

/-- On an edge from a slot to a boundary point all marks go onto that point. -/
lemma minimalPoint_of_head {x : DiagramEdge T} {y : Fin T.numCrossings × Fin 4} {j : Fin b}
    (h : x.1 = .inl y) (h' : T.edge x.1 = .inr j) (k : Fin (ν.edgeMarks x)) :
    minimalPoint ν (.inl ⟨x, k⟩) = .inr j := by
  have key : ∀ (z z' : (Fin T.numCrossings × Fin 4) ⊕ Fin b) hz,
      z = .inl y → z' = .inr j → boundaryEnd z z' hz = j := by
    rintro _ _ _ rfl rfl
    rfl
  exact (dif_neg (by simp [h, h ▸ h'])).trans (congrArg _ (key _ _ _ h h'))

/-- On an edge between two slots all marks go onto the one mark. -/
lemma minimalPoint_of_inner {x : DiagramEdge T} {y z : Fin T.numCrossings × Fin 4}
    (h : x.1 = .inl y) (h' : T.edge x.1 = .inl z) (k : Fin (ν.edgeMarks x)) :
    minimalPoint ν (.inl ⟨x, k⟩) =
      .inl (.inl ⟨x, ⟨0, by simp [edgeMarks_minimal, h, h ▸ h']⟩⟩) :=
  dif_pos (by simp [h, h ▸ h'])

lemma minimalPoint_circle (f : Fin T.numFreeCircles) (k : Fin (ν.circleMarks f)) :
    minimalPoint ν (.inr ⟨f, k⟩) = .inl (.inr ⟨f, ⟨0, Nat.one_pos⟩⟩) :=
  rfl

/-- The points of an edge in the least marking are all one, unless it joins two boundary points. -/
lemma map_edgePoints_of_slot {x : DiagramEdge T}
    (hx : x.1.isLeft ∨ (T.edge x.1).isLeft) :
    ∃ v, (Marking.minimal T).edgePoints x = [v] ∧
      ∀ p ∈ ν.edgePoints x,
        collapsePoint (Marking.minimal T) ν (minimalPoint ν) p = v := by
  have hm : ∀ (π : (Marking.minimal T).Ring) (k : Fin (ν.edgeMarks x)),
      (Marking.minimal T).pointOf (minimalPoint ν (.inl ⟨x, k⟩)) = π →
        collapsePoint (Marking.minimal T) ν (minimalPoint ν) (X (.inl ⟨x, k⟩)) = π :=
    fun π k h => (collapsePoint_X _ _ _ _).trans h
  rcases h : x.1 with y | j <;> rcases h' : T.edge x.1 with z | j'
  · have he : (Marking.minimal T).edgeMarks x = 1 := by simp [edgeMarks_minimal, h, h ▸ h']
    refine ⟨X (.inl ⟨x, ⟨0, he.symm ▸ Nat.one_pos⟩⟩), ?_, fun p hp => ?_⟩
    · refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
      · simp [edgePoints, endPoint, h, h ▸ h', he]
      · have hi : i = 0 := by simpa using h₂
        subst hi
        simp [edgePoints, endPoint, h, h ▸ h']
    · simp only [edgePoints, endPoint, h, h ▸ h', Sum.elim_inl, List.nil_append,
        List.append_nil, List.mem_ofFn] at hp
      obtain ⟨k, rfl⟩ := hp
      exact hm _ k (by rw [minimalPoint_of_inner ν h h']; rfl)
  · have he : (Marking.minimal T).edgeMarks x = 0 := by simp [edgeMarks_minimal, h, h ▸ h']
    refine ⟨C (X j'), ?_, fun p hp => ?_⟩
    · simp [edgePoints, endPoint, h, h ▸ h', List.ofFn_eq_nil_iff.2 he]
    · simp only [edgePoints, endPoint, h, h ▸ h', Sum.elim_inl, Sum.elim_inr, List.nil_append,
        List.mem_append, List.mem_ofFn, List.mem_singleton] at hp
      rcases hp with ⟨k, rfl⟩ | rfl
      · exact hm _ k (by rw [minimalPoint_of_head ν h h']; rfl)
      · exact collapsePoint_C _ _ _ _
  · have he : (Marking.minimal T).edgeMarks x = 0 := by simp [edgeMarks_minimal, h]
    refine ⟨C (X j), ?_, fun p hp => ?_⟩
    · simp [edgePoints, endPoint, h, h ▸ h', List.ofFn_eq_nil_iff.2 he]
    · simp only [edgePoints, endPoint, h, h ▸ h', Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.mem_append, List.mem_ofFn, List.mem_singleton] at hp
      rcases hp with rfl | ⟨k, rfl⟩
      · exact collapsePoint_C _ _ _ _
      · exact hm _ k (by rw [minimalPoint_of_tail ν h]; rfl)
  · simp [h, h ▸ h'] at hx

/-- The arcs of an edge become that of the least marking and loops. -/
lemma exists_perm_edgeArcs (x : DiagramEdge T) :
    ∃ S : List ((Marking.minimal T).Ring × (Marking.minimal T).Ring), (∀ a ∈ S, a.1 = a.2) ∧
      ((Marking.minimal T).edgeArcs x ++ S).Perm
        ((ν.edgeArcs x).map (Prod.map (collapsePoint (Marking.minimal T) ν (minimalPoint ν))
          (collapsePoint (Marking.minimal T) ν (minimalPoint ν)))) := by
  set φ := collapsePoint (Marking.minimal T) ν (minimalPoint ν)
  by_cases hx : x.1.isLeft ∨ (T.edge x.1).isLeft
  · obtain ⟨v, hv, hp⟩ := map_edgePoints_of_slot ν hx
    refine ⟨(ν.edgeArcs x).map (Prod.map φ φ), fun a ha => ?_, ?_⟩
    · obtain ⟨⟨p, q⟩, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨h₁, h₂⟩ := List.of_mem_zip hq
      exact (hp p (List.mem_of_mem_tail h₁)).trans (hp q h₂).symm
    · simp [edgeArcs, hv]
  · obtain ⟨j, h⟩ : ∃ j, x.1 = .inr j := Sum.isRight_iff.1 (by simpa using fun h => hx (.inl h))
    obtain ⟨j', h'⟩ : ∃ j, T.edge x.1 = .inr j :=
      Sum.isRight_iff.1 (by simpa using fun h => hx (.inr h))
    have hν : (ν.edgePoints x).map φ =
        List.replicate (ν.edgeMarks x + 1) (C (X j)) ++ [C (X j')] := by
      simp only [edgePoints, endPoint, h, h ▸ h', Sum.elim_inr, List.map_append, List.map_ofFn,
        List.map_cons, List.map_nil, φ, collapsePoint_C, List.replicate_succ,
        List.cons_append]
      congr 2
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp [collapsePoint_X, minimalPoint_of_tail ν h, pointOf]
    have he : (Marking.minimal T).edgeMarks x = 0 := by simp [edgeMarks_minimal, h]
    refine ⟨List.replicate (ν.edgeMarks x) (C (X j), C (X j)), fun a ha => ?_, ?_⟩
    · rw [List.eq_of_mem_replicate ha]
    · rw [edgeArcs, edgeArcs, ← List.zip_map, List.map_tail, hν, zip_tail_replicate_append]
      simp only [edgePoints, endPoint, h, h ▸ h', Sum.elim_inr, List.ofFn_eq_nil_iff.2 he,
        List.append_nil, List.singleton_append, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_left]
      exact (List.perm_append_singleton _ _).symm

/-- The arcs of a free circle become the loop at its mark and more loops. -/
lemma exists_perm_circleArcs {f : Fin T.numFreeCircles} (hf : 0 < ν.circleMarks f) :
    ∃ S : List ((Marking.minimal T).Ring × (Marking.minimal T).Ring), (∀ a ∈ S, a.1 = a.2) ∧
      ((Marking.minimal T).circleArcs f ++ S).Perm
        ((ν.circleArcs f).map (Prod.map (collapsePoint (Marking.minimal T) ν (minimalPoint ν))
          (collapsePoint (Marking.minimal T) ν (minimalPoint ν)))) := by
  set φ := collapsePoint (Marking.minimal T) ν (minimalPoint ν)
  let v : (Marking.minimal T).Ring := X (.inr ⟨f, ⟨0, Nat.one_pos⟩⟩)
  refine ⟨List.replicate (ν.circleMarks f - 1) (v, v),
    fun a ha => by rw [List.eq_of_mem_replicate ha], List.Perm.of_eq ?_⟩
  have hν : (ν.circlePoints f).map φ = List.replicate (ν.circleMarks f) v :=
    List.eq_replicate_iff.2 ⟨by simp [circlePoints], fun p hp => by
      simp only [circlePoints, List.map_ofFn, List.mem_ofFn] at hp
      obtain ⟨k, rfl⟩ := hp
      exact collapsePoint_X _ _ _ _⟩
  have hμ : (Marking.minimal T).circlePoints f = [v] := rfl
  rw [circleArcs, circleArcs, hμ, ← List.zip_map, List.map_rotate, hν, List.rotate_replicate,
    List.zip_replicate, List.rotate_singleton]
  show [(v, v)] ++ _ = _
  rw [show [(v, v)] = List.replicate 1 (v, v) from rfl, List.replicate_append_replicate]
  congr 1
  rw [Nat.min_self]
  omega

/-- A marking with a mark on each free circle collapses onto the least one. -/
theorem exists_collapse_minimal (hν : ∀ f, 0 < ν.circleMarks f) :
    Nonempty (Collapse (Marking.minimal T) ν) := by
  classical
  set φ := collapsePoint (Marking.minimal T) ν (minimalPoint ν)
  choose S hS hperm using exists_perm_edgeArcs ν
  choose S' hS' hperm' using fun f => exists_perm_circleArcs ν (hν f)
  let loops := (edgeList T).flatMap S ++ (List.finRange T.numFreeCircles).flatMap S'
  have hloops : ∀ a ∈ loops, a.1 = a.2 := by
    intro a ha
    simp only [loops, List.mem_append, List.mem_flatMap] at ha
    rcases ha with ⟨x, -, ha⟩ | ⟨f, -, ha⟩
    exacts [hS x a ha, hS' f a ha]
  have hp : ((Marking.minimal T).arcs ++ loops).Perm (ν.arcs.map (Prod.map φ φ)) := by
    refine List.Perm.trans (l₂ := (edgeList T).flatMap
        (fun x => (Marking.minimal T).edgeArcs x ++ S x) ++
      (List.finRange T.numFreeCircles).flatMap
        (fun f => (Marking.minimal T).circleArcs f ++ S' f)) ?_ ?_
    · simp only [arcs, loops, List.append_assoc]
      refine List.Perm.trans ?_ ((List.flatMap_append_perm _ _ _).append
        (List.flatMap_append_perm _ _ _))
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · simp only [arcs, List.map_append, List.map_flatMap]
      exact (List.Perm.flatMap_left _ fun x _ => hperm x).append
        (List.Perm.flatMap_left _ fun f _ => hperm' f)
  let place : Fin ((Marking.minimal T).arcs ++ loops).length → Fin ν.arcs.length :=
    fun i => Fin.cast (List.length_map _) (hp.idxBij i)
  have hget : ∀ i, Prod.map φ φ (ν.arcs.get (place i)) =
      ((Marking.minimal T).arcs ++ loops).get i := fun i => by
    simp only [List.get_eq_getElem, place]
    exact (List.getElem_map _).symm.trans (hp.getElem_idxBij_eq_getElem i)
  refine ⟨{
    mark := Sum.map (fun m => ⟨m.1, ⟨0, ?_⟩⟩) fun m => ⟨m.1, ⟨0, hν m.1⟩⟩
    retract := minimalPoint ν
    retract_mark := ?_
    line_retract := ?_
    slotVariable_retract := fun y => ?_
    arc := fun j => place (Fin.cast (List.length_append).symm (Fin.castAdd _ j))
    injective_arc := fun i j h => ?_
    arc_retract := fun j => ?_
    arc_retract_of_notMem := fun k hk => ?_ }⟩
  · have h := m.2.pos
    rw [edgeMarks_minimal] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Sum.isLeft_iff] at hc
      obtain ⟨⟨y, hy⟩, z, hz⟩ := hc
      exact ν.edgeMarks_pos m.1 y z hy hz
    · omega
  · rintro (⟨x, k⟩ | ⟨f, k⟩)
    · have h := k.pos
      rw [edgeMarks_minimal] at h
      split at h
      · next hc =>
        have hk : (k : ℕ) < 1 := lt_of_lt_of_eq k.2 (if_pos hc)
        simp only [Bool.and_eq_true, Sum.isLeft_iff] at hc
        obtain ⟨⟨y, hy⟩, z, hz⟩ := hc
        show minimalPoint ν (.inl ⟨x, _⟩) = _
        rw [minimalPoint_of_inner ν hy hz, show k = ⟨0, k.pos⟩ from Fin.ext (by simp only; omega)]
      · omega
    · show minimalPoint ν (.inr ⟨f, _⟩) = _
      rw [minimalPoint_circle, show k = ⟨0, Nat.one_pos⟩ from Fin.ext (by
        have h : (k : ℕ) < 1 := k.2
        simp only
        omega)]
  · rintro (⟨x, k⟩ | ⟨f, k⟩)
    · rcases h : x.1 with y | j
      · rcases h' : T.edge x.1 with z | j'
        · rw [minimalPoint_of_inner ν h h']
          rfl
        · rw [minimalPoint_of_head ν h h']
          exact ⟨x, rfl, .inr h'⟩
      · rw [minimalPoint_of_tail ν h]
        exact ⟨x, rfl, .inl h⟩
    · rw [minimalPoint_circle]
      rfl
  · have key : ∀ x : DiagramEdge T, x.1.isLeft ∨ (T.edge x.1).isLeft →
        φ ((ν.edgePoints x).head (ν.edgePoints_ne_nil x)) =
          ((Marking.minimal T).edgePoints x).head (edgePoints_ne_nil _ x) ∧
        φ ((ν.edgePoints x).getLast (ν.edgePoints_ne_nil x)) =
          ((Marking.minimal T).edgePoints x).getLast (edgePoints_ne_nil _ x) := fun x hx => by
      obtain ⟨v, hv, hpt⟩ := map_edgePoints_of_slot ν hx
      simp only [hv, List.head_cons, List.getLast_singleton]
      exact ⟨hpt _ (List.head_mem _), hpt _ (List.getLast_mem _)⟩
    unfold slotVariable
    split
    · exact (key _ (.inl rfl)).1
    · exact (key _ (.inr (by rw [T.edge_edge]; rfl))).2
  · exact Fin.castAdd_injective _ _ (Fin.cast_injective _
      (hp.idxBij_injective (Fin.cast_injective _ h)))
  · rw [hget]
    simp
  · obtain ⟨i, hi⟩ := hp.idxBij_surjective (Fin.cast (List.length_map _).symm k)
    obtain rfl : place i = k := by
      simp [place, hi]
    have hlt : (Marking.minimal T).arcs.length ≤ i := by
      by_contra hlt
      exact hk ⟨⟨i, by omega⟩, rfl⟩
    have h := hget i
    simp only [List.get_eq_getElem] at h
    rw [List.getElem_append_right hlt] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd] at h₁ h₂
    simp only [List.get_eq_getElem]
    exact h₁.trans ((hloops _ (List.getElem_mem _)).trans h₂.symm)

end Canon.LinkHomology.KhovanovRozansky.Marking

end
