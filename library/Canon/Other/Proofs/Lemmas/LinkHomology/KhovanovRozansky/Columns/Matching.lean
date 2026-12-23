import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.FilledMarking
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# Matchings of markings of tangle codes

A matching of two marked codes on the same boundary matches parts of their crossings, marks and
arcs, the boundary points matching by their numbers, as a local replacement does for diagrams of
links. What is not matched is inside. Matchings of markings of codes without boundary are local
replacements.

## Main definitions

* `MarkingMatching`: such a matching;
* `MarkingMatching.HasDistinctBoundary`: matched points are at most one end of what is inside;
* `MarkingMatching.toReplacement`: the local replacement.

## Main results

* `MarkingMatching.hasDistinctBoundary_bot`: with all inside, the boundary is distinct.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D)

/-- The variable is a mark or a boundary point. -/
def IsPoint (p : μ.Ring) : Prop :=
  (∃ m, p = X m) ∨ ∃ i, p = C (X i)

lemma isPoint_of_mem_endPoint {z : (Fin D.numCrossings × Fin 4) ⊕ Fin b} {p : μ.Ring}
    (hp : p ∈ μ.endPoint z) : μ.IsPoint p := by
  rcases z with y | i
  · simp [endPoint] at hp
  · exact .inr ⟨i, by simpa [endPoint] using hp⟩

lemma isPoint_of_mem_itemHead {z : μ.Item} {p : μ.Ring} (hp : p ∈ μ.itemHead z) :
    μ.IsPoint p := by
  rcases z with x | m
  · exact μ.isPoint_of_mem_endPoint hp
  · exact .inl ⟨m, by simpa [itemHead] using hp⟩

lemma isPoint_of_mem_itemTail {z : μ.Item} {p : μ.Ring} (hp : p ∈ μ.itemTail z) :
    μ.IsPoint p := by
  rcases z with x | m
  · exact μ.isPoint_of_mem_endPoint hp
  · exact .inl ⟨m, by simpa [itemTail] using hp⟩

lemma isPoint_slotVariable (y : Fin D.numCrossings × Fin 4) : μ.IsPoint (μ.slotVariable y) := by
  cases h : isSource D (.inl y)
  · exact μ.isPoint_of_mem_itemTail
      (by rw [μ.itemTail_next_symm_target y h]; exact List.mem_singleton_self _)
  · exact μ.isPoint_of_mem_itemHead
      (by rw [μ.itemHead_next_source y h]; exact List.mem_singleton_self _)

lemma length_itemHead_le (z : μ.Item) : (μ.itemHead z).length ≤ 1 := by
  rcases z with x | m
  exacts [μ.length_endPoint_le _, le_of_eq rfl]

lemma length_itemTail_le (z : μ.Item) : (μ.itemTail z).length ≤ 1 := by
  rcases z with x | m
  exacts [μ.length_endPoint_le _, le_of_eq rfl]

lemma length_itemArcs_le (z : μ.Item) : (μ.itemArcs z).length ≤ 1 := by
  rw [itemArcs]
  match μ.itemHead (μ.next z), μ.length_itemHead_le (μ.next z) with
  | [], _ => simp
  | [p], _ => simpa using μ.length_itemTail_le z

/-- Each arc is the arc from one item. -/
theorem exists_arcItem : ∃ item : Fin μ.arcs.length → μ.Item, Function.Injective item ∧
    ∀ j, μ.itemHead (μ.next (item j)) = [(μ.arcs.get j).1] ∧
      μ.itemTail (item j) = [(μ.arcs.get j).2] := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_get_eq
    (fun r : Σ z, Fin (μ.itemArcs z).length => (μ.itemArcs r.1).get r.2) μ.arcs (by
      rw [μ.coe_arcs, Fintype.sum_sigma]
      have hsum : ∀ L : List (μ.Ring × μ.Ring), L.length ≤ 1 →
          (L : Multiset (μ.Ring × μ.Ring)) = ∑ r : Fin L.length, {L.get r} := fun L hL => by
        match L, hL with
        | [], _ => rfl
        | [p], _ => simp
      exact Finset.sum_congr rfl fun z _ => hsum _ (μ.length_itemArcs_le z))
  refine ⟨fun j => (e.symm j).1, fun j j' h => ?_, fun j => ?_⟩
  · refine e.symm.injective ?_
    change (e.symm j).1 = (e.symm j').1 at h
    generalize e.symm j = r, e.symm j' = r' at h ⊢
    obtain ⟨z, r⟩ := r
    obtain ⟨z', r'⟩ := r'
    obtain rfl : z = z' := h
    have := μ.length_itemArcs_le z
    rw [Fin.ext (show r.val = r'.val by omega)]
  · have hj := he (e.symm j)
    rw [e.apply_symm_apply] at hj
    have hmem : μ.arcs.get j ∈ μ.itemArcs (e.symm j).1 := hj ▸ List.get_mem _ _
    simp only [itemArcs, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨p, hp, q, hq, hpq⟩ := hmem
    have key : ∀ (L : List μ.Ring), L.length ≤ 1 → ∀ x ∈ L, L = [x] := by
      intro L hL x hx
      match L, hL with
      | [], _ => simp at hx
      | [y], _ => rw [List.mem_singleton.1 hx]
    rw [← hpq]
    exact ⟨key _ (μ.length_itemHead_le _) p hp, key _ (μ.length_itemTail_le _) q hq⟩

lemma isPoint_arc (j : Fin μ.arcs.length) :
    μ.IsPoint (μ.arcs.get j).1 ∧ μ.IsPoint (μ.arcs.get j).2 := by
  obtain ⟨item, -, h⟩ := μ.exists_arcItem
  exact ⟨μ.isPoint_of_mem_itemHead ((h j).1 ▸ List.mem_singleton_self _),
    μ.isPoint_of_mem_itemTail ((h j).2 ▸ List.mem_singleton_self _)⟩

end Marking

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- Two variables are matched marks or the same boundary point. -/
def PointsMatch {ν : Marking D} {ν' : Marking D'} (σ : ν.InternalMark ≃. ν'.InternalMark)
    (p : ν.Ring) (p' : ν'.Ring) : Prop :=
  (∃ m m', m' ∈ σ m ∧ p = X m ∧ p' = X m') ∨ ∃ i, p = C (X i) ∧ p' = C (X i)

/-- A matching of parts of two marked codes on one boundary, keeping signs, the variables at the
slots and those of the arcs. -/
structure MarkingMatching (ν : Marking D) (ν' : Marking D') where
  /-- The matched crossings. -/
  crossings : Fin D.numCrossings ≃. Fin D'.numCrossings
  /-- The matched marks. -/
  marks : ν.InternalMark ≃. ν'.InternalMark
  /-- The matched arcs. -/
  arcs : Fin ν.arcs.length ≃. Fin ν'.arcs.length
  isPositive_eq : ∀ c c', c' ∈ crossings c → D'.isPositive c' = D.isPositive c
  slot_eq : ∀ c c', c' ∈ crossings c → ∀ s : Fin 4,
    PointsMatch marks (ν.slotVariable (c, s)) (ν'.slotVariable (c', s))
  arc_eq : ∀ j j', j' ∈ arcs j → PointsMatch marks (ν.arcs.get j).1 (ν'.arcs.get j').1 ∧
    PointsMatch marks (ν.arcs.get j).2 (ν'.arcs.get j').2

namespace MarkingMatching

variable {ν : Marking D} {ν' : Marking D'}

/-- Nothing is matched: all is inside. -/
instance : Bot (MarkingMatching ν ν') :=
  ⟨{  crossings := ⊥
      marks := ⊥
      arcs := ⊥
      isPositive_eq := fun _ _ h => by simp at h
      slot_eq := fun _ _ h => by simp at h
      arc_eq := fun _ _ h => by simp at h }⟩

/-- All is matched with itself: nothing is inside. -/
protected def refl (ν : Marking D) : MarkingMatching ν ν where
  crossings := .refl _
  marks := .refl _
  arcs := .refl _
  isPositive_eq c c' h := by
    obtain rfl : c = c' := by simpa using h
    rfl
  slot_eq c c' h s := by
    obtain rfl : c = c' := by simpa using h
    rcases ν.isPoint_slotVariable (c, s) with ⟨m, hm⟩ | hi
    · exact .inl ⟨m, m, by simp, hm, hm⟩
    · obtain ⟨i, hi⟩ := hi
      exact .inr ⟨i, hi, hi⟩
  arc_eq j j' h := by
    obtain rfl : j = j' := by simpa using h
    have key : ∀ p, ν.IsPoint p → PointsMatch (PEquiv.refl ν.InternalMark) p p := by
      rintro p (⟨m, hm⟩ | ⟨i, hi⟩)
      exacts [.inl ⟨m, m, by simp, hm, hm⟩, .inr ⟨i, hi, hi⟩]
    exact ⟨key _ (ν.isPoint_arc j).1, key _ (ν.isPoint_arc j).2⟩

/-- One matching matches less than another: it has more inside. -/
instance : LE (MarkingMatching ν ν') :=
  ⟨fun M M' => M.crossings ≤ M'.crossings ∧ M.marks ≤ M'.marks ∧ M.arcs ≤ M'.arcs⟩

lemma bot_le (M : MarkingMatching ν ν') : ⊥ ≤ M :=
  ⟨_root_.bot_le, _root_.bot_le, _root_.bot_le⟩

protected lemma le_refl (M : MarkingMatching ν ν') : M ≤ M :=
  ⟨_root_.le_rfl, _root_.le_rfl, _root_.le_rfl⟩

variable (M : MarkingMatching ν ν')

/-- The matching in the other direction. -/
def symm : MarkingMatching ν' ν where
  crossings := M.crossings.symm
  marks := M.marks.symm
  arcs := M.arcs.symm
  isPositive_eq c c' h := (M.isPositive_eq c' c ((PEquiv.mem_iff_mem _).1 h)).symm
  slot_eq c c' h s :=
    (M.slot_eq c' c ((PEquiv.mem_iff_mem _).1 h) s).imp
      (fun ⟨m, m', hm, hp, hp'⟩ => ⟨m', m, (PEquiv.mem_iff_mem _).2 hm, hp', hp⟩)
      fun ⟨i, hp, hp'⟩ => ⟨i, hp', hp⟩
  arc_eq j j' h :=
    (M.arc_eq j' j ((PEquiv.mem_iff_mem _).1 h)).imp
      (fun h => h.imp (fun ⟨m, m', hm, hp, hp'⟩ => ⟨m', m, (PEquiv.mem_iff_mem _).2 hm, hp', hp⟩)
        fun ⟨i, hp, hp'⟩ => ⟨i, hp', hp⟩)
      fun h => h.imp (fun ⟨m, m', hm, hp, hp'⟩ => ⟨m', m, (PEquiv.mem_iff_mem _).2 hm, hp', hp⟩)
        fun ⟨i, hp, hp'⟩ => ⟨i, hp', hp⟩

/-- A matched mark or a boundary point. -/
def IsMatchedPoint (p : ν.Ring) : Prop :=
  (∃ m m', m' ∈ M.marks m ∧ p = X m) ∨ ∃ i, p = C (X i)

/-- The variable at an end of what is inside. -/
def innerEnd :
    {y : Fin D.numCrossings × Fin 4 // M.crossings y.1 = none} ⊕
      {j : Fin ν.arcs.length // M.arcs j = none} × Bool → ν.Ring :=
  Sum.elim (fun y => ν.slotVariable y.1) fun j =>
    if j.2 then (ν.arcs.get j.1.1).1 else (ν.arcs.get j.1.1).2

/-- A matched mark or boundary point is at most one end of what is inside. -/
def HasDistinctBoundary : Prop :=
  ∀ e e', M.IsMatchedPoint (M.innerEnd e) → M.innerEnd e = M.innerEnd e' → e = e'

/-- With all inside, the boundary is distinct. -/
theorem hasDistinctBoundary_bot : (⊥ : MarkingMatching ν ν').HasDistinctBoundary := by
  intro e e' hm he
  obtain ⟨i, hi⟩ := hm.resolve_left fun ⟨m, m', h, _⟩ => by
    exact absurd (h : m' ∈ (⊥ : ν.InternalMark ≃. ν'.InternalMark) m) (by simp)
  obtain ⟨item, hinj, hitem⟩ := ν.exists_arcItem
  -- an end is at the head or at the tail of an item
  let side : {y : Fin D.numCrossings × Fin 4 // (⊥ : MarkingMatching ν ν').crossings y.1 = none} ⊕
      {j : Fin ν.arcs.length // (⊥ : MarkingMatching ν ν').arcs j = none} × Bool →
      ν.Item ⊕ ν.Item :=
    Sum.elim (fun y => if h : isSource D (.inl y.1) = true then .inl (.inl ⟨.inl y.1, h⟩)
        else .inr (ν.next.symm (.inl ⟨D.edge (.inl y.1), by
          rw [isSource_edge]; simpa using h⟩)))
      fun j => if j.2 then .inl (item j.1.1) else .inr (item j.1.1)
  have hside : ∀ e, Sum.elim (fun z => ν.itemHead (ν.next z)) ν.itemTail (side e) =
      [(⊥ : MarkingMatching ν ν').innerEnd e] := by
    rintro (y | ⟨j, _ | _⟩)
    · simp only [side, innerEnd, Sum.elim_inl]
      split
      · next h => exact ν.itemHead_next_source _ h
      · next h => exact ν.itemTail_next_symm_target _ (by simpa using h)
    · exact (hitem j.1).2
    · exact (hitem j.1).1
  have hslot : ∀ y : Fin D.numCrossings × Fin 4, ∀ h : isSource D (.inl y) = true,
      ν.itemTail (.inl ⟨.inl y, h⟩) = [] := fun _ _ => rfl
  have hside' : Function.Injective side := by
    rintro (y | ⟨j, _ | _⟩) (y' | ⟨j', _ | _⟩) h <;>
      simp only [side, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] at h
    · split at h <;> split at h
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
        exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · simp only [Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq,
          Subtype.mk.injEq] at h
        exact congrArg Sum.inl (Subtype.ext h)
    · split at h
      · exact absurd h Sum.inl_ne_inr
      · have hn := congrArg ν.next (Sum.inr_injective h)
        rw [Equiv.apply_symm_apply] at hn
        have := (hitem j'.1).1
        rw [← hn] at this
        simp [Marking.itemHead, Marking.endPoint, D.edge_edge] at this
    · split at h
      · have := (hitem j'.1).2
        rw [← Sum.inl_injective h, hslot] at this
        simp at this
      · exact absurd h Sum.inr_ne_inl
    · split at h
      · exact absurd h Sum.inr_ne_inl
      · have hn := congrArg ν.next (Sum.inr_injective h)
        rw [Equiv.apply_symm_apply] at hn
        have := (hitem j.1).1
        rw [hn] at this
        simp [Marking.itemHead, Marking.endPoint, D.edge_edge] at this
    · rw [Subtype.ext (hinj (Sum.inr_injective h))]
    · exact absurd h Sum.inr_ne_inl
    · split at h
      · have := (hitem j.1).2
        rw [Sum.inl_injective h, hslot] at this
        simp at this
      · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · rw [Subtype.ext (hinj (Sum.inl_injective h))]
  refine hside' ?_
  have h₁ := hside e
  have h₂ := hside e'
  rw [hi] at h₁
  rw [← he, hi] at h₂
  generalize side e = u, side e' = u' at h₁ h₂ ⊢
  -- the boundary point is the end of one edge
  have hhead : ∀ z, ν.itemHead z = [C (X i)] →
      ∃ x : DiagramEdge D, z = .inl x ∧ D.edge x.1 = .inr i := by
    rintro (x | m) hz
    · refine ⟨x, rfl, ?_⟩
      rcases hy : D.edge x.1 with y | o
      · simp [Marking.itemHead, Marking.endPoint, hy] at hz
      · simp [Marking.itemHead, Marking.endPoint, hy, X_injective.eq_iff] at hz
        rw [hz]
    · exact absurd (List.singleton_injective hz) fun h => by
        simpa [coeff_X, coeff_C, eq_comm] using congrArg (coeff (Finsupp.single m 1)) h
  have htail : ∀ z, ν.itemTail z = [C (X i)] →
      ∃ x : DiagramEdge D, z = .inl x ∧ x.1 = .inr i := by
    rintro (x | m) hz
    · refine ⟨x, rfl, ?_⟩
      rcases hy : x.1 with y | o
      · simp [Marking.itemTail, Marking.endPoint, hy] at hz
      · simp [Marking.itemTail, Marking.endPoint, hy, X_injective.eq_iff] at hz
        rw [hz]
    · exact absurd (List.singleton_injective hz) fun h => by
        simpa [coeff_X, coeff_C, eq_comm] using congrArg (coeff (Finsupp.single m 1)) h
  rcases u with z | z <;> rcases u' with z' | z' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h₁ h₂
  · obtain ⟨x, hx, hxi⟩ := hhead _ h₁
    obtain ⟨x', hx', hxi'⟩ := hhead _ h₂
    obtain rfl : x = x' := Subtype.ext (D.edge.injective (hxi.trans hxi'.symm))
    rw [ν.next.injective (hx.trans hx'.symm)]
  · obtain ⟨x, -, hxi⟩ := hhead _ h₁
    obtain ⟨x', -, hxi'⟩ := htail _ h₂
    have h := isSource_edge D x.1
    rw [hxi, ← hxi', x'.2, x.2] at h
    exact absurd h (by simp)
  · obtain ⟨x, -, hxi⟩ := htail _ h₁
    obtain ⟨x', -, hxi'⟩ := hhead _ h₂
    have h := isSource_edge D x'.1
    rw [hxi', ← hxi, x.2, x'.2] at h
    exact absurd h (by simp)
  · obtain ⟨x, hx, hxi⟩ := htail _ h₁
    obtain ⟨x', hx', hxi'⟩ := htail _ h₂
    obtain rfl : x = x' := Subtype.ext (hxi.trans hxi'.symm)
    rw [hx, hx']

end MarkingMatching

namespace MarkingMatching

variable {D D' : LinkDiagram} {μ : LinkMarking D} {μ' : LinkMarking D'}
  (M : MarkingMatching μ μ') (h : ∀ f, 0 < μ.circleMarks f) (h' : ∀ f, 0 < μ'.circleMarks f)

/-- The local replacement of a matching of markings of diagrams of links. -/
def toReplacement : DiagramMatching D D' where
  marking := μ
  marking' := μ'
  circleMarks_pos := h
  circleMarks_pos' := h'
  crossings := M.crossings
  marks := M.marks
  arcs := M.arcs
  isPositive_eq := M.isPositive_eq
  slot_eq c c' hc s := by
    obtain ⟨m, m', hm, hp, hp'⟩ | ⟨i, -⟩ := M.slot_eq c c' hc s
    exacts [⟨m, m', hm, hp, hp'⟩, i.elim0]
  arc_eq j j' hj := by
    obtain ⟨h₁, h₂⟩ := M.arc_eq j j' hj
    obtain ⟨m, m', hm, hp, hp'⟩ | ⟨i, -⟩ := h₁
    · obtain ⟨q, q', hq, hr, hr'⟩ | ⟨i, -⟩ := h₂
      · exact ⟨m, m', q, q', hm, hq, Prod.ext hp hr, Prod.ext hp' hr'⟩
      · exact i.elim0
    · exact i.elim0

lemma hasDistinctBoundary_toReplacement (hM : M.HasDistinctBoundary) :
    (M.toReplacement h h').HasDistinctBoundary := fun e e' m m' hm he he' =>
  hM e e' (.inl ⟨m, m', hm, he⟩) (he.trans he'.symm)

lemma symm_toReplacement : (M.toReplacement h h').symm = M.symm.toReplacement h' h :=
  rfl

end MarkingMatching

end Canon.LinkHomology.KhovanovRozansky
