import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsidePure

/-!
# Collapses outside compose

Markings that collapse onto markings that collapse again collapse onto the last, and where both
collapses are outside so is their composite. A mark with an end inside goes onto one with an end
inside, on either diagram.

## Main definitions

* `LinkMarking.Collapse.trans`, `DiagramMatching.OutsideCollapse.trans`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

/-- Collapses compose. -/
def LinkMarking.Collapse.trans {D : LinkDiagram} {κ μ ν : LinkMarking D}
    (C : LinkMarking.Collapse κ μ) (C' : LinkMarking.Collapse μ ν) :
    LinkMarking.Collapse κ ν where
  mark := C'.mark ∘ C.mark
  retract := C.retract ∘ C'.retract
  retract_mark m := by simp [C'.retract_mark, C.retract_mark]
  toMark_retract x := by rw [Function.comp_apply, C.toMark_retract, C'.toMark_retract]
  slotVariable_retract y := by
    rw [← rename_rename, C'.slotVariable_retract, C.slotVariable_retract]
  arc := C'.arc ∘ C.arc
  injective_arc := C'.injective_arc.comp C.injective_arc
  arc_retract j := by
    rw [← C.arc_retract, Function.comp_apply, ← C'.arc_retract]
    simp [Prod.map, rename_rename]
  arc_retract_of_notMem j hj := by
    rw [← rename_rename, ← rename_rename]
    by_cases h : j ∈ Set.range C'.arc
    · obtain ⟨i, rfl⟩ := h
      have hi := C.arc_retract_of_notMem i fun ⟨u, hu⟩ => hj ⟨u, congrArg C'.arc hu⟩
      rwa [← C'.arc_retract i] at hi
    · exact congrArg (rename C.retract) (C'.arc_retract_of_notMem j h)

namespace DiagramMatching.OutsideCollapse

variable {D D' : LinkDiagram} {L₀ L₁ L : DiagramMatching D D'}

/-- A mark with an end inside goes onto one with an end inside. -/
lemma isBoundary_retract (C : OutsideCollapse L₀ L) {x : L.marking.InternalMark}
    (hx : L.IsBoundary x) : L₀.IsBoundary (C.left.retract x) := by
  obtain ⟨e, he, hv⟩ := hx
  rcases e with ⟨c, k⟩ | ⟨i, q⟩
  · refine ⟨.inl (c, k), (congrFun (congrArg DFunLike.coe C.crossings_eq) c).trans he, ?_⟩
    show L₀.marking.slotVariable (c, k) = _
    rw [← C.left.slotVariable_retract, show L.marking.slotVariable (c, k) = X x from hv, rename_X]
  · obtain ⟨j, rfl⟩ : i ∈ Set.range C.left.arc := by_contra fun hn => C.arcs_ne_none i hn he
    refine ⟨.inr (j, q), (C.arcs_eq_none_iff j).1 he, ?_⟩
    change (if q then (L.marking.arcs.get (C.left.arc j)).1
      else (L.marking.arcs.get (C.left.arc j)).2) = _ at hv
    show (if q then (L₀.marking.arcs.get j).1 else (L₀.marking.arcs.get j).2) = _
    rw [← C.left.arc_retract]
    cases q <;>
      simp only [Bool.false_eq_true, if_false, if_true, Prod.map_fst, Prod.map_snd] at hv ⊢ <;>
      rw [hv, rename_X]

/-- A mark with an end inside the second diagram goes onto one with an end inside it. -/
lemma isBoundary_retract_right (C : OutsideCollapse L₀ L) {x : L.marking'.InternalMark}
    (hx : L.symm.IsBoundary x) : L₀.symm.IsBoundary (C.right.retract x) := by
  obtain ⟨e, he, hv⟩ := hx
  rcases e with ⟨c, k⟩ | ⟨i, q⟩
  · refine ⟨.inl (c, k), (congrFun (congrArg
      (fun σ : Fin D.numCrossings ≃. Fin D'.numCrossings => ⇑σ.symm) C.crossings_eq) c).trans
      he, ?_⟩
    show L₀.marking'.slotVariable (c, k) = _
    rw [← C.right.slotVariable_retract, show L.marking'.slotVariable (c, k) = X x from hv,
      rename_X]
    rfl
  · obtain ⟨j, rfl⟩ : i ∈ Set.range C.right.arc :=
      by_contra fun hn => C.arcs_symm_ne_none i hn he
    refine ⟨.inr (j, q), (C.arcs_symm_eq_none_iff j).1 he, ?_⟩
    change (if q then (L.marking'.arcs.get (C.right.arc j)).1
      else (L.marking'.arcs.get (C.right.arc j)).2) = _ at hv
    show (if q then (L₀.marking'.arcs.get j).1 else (L₀.marking'.arcs.get j).2) = _
    rw [← C.right.arc_retract]
    cases q <;>
      simp only [Bool.false_eq_true, if_false, if_true, Prod.map_fst, Prod.map_snd] at hv ⊢ <;>
      exact (congrArg (rename C.right.retract) hv).trans (rename_X _ _)

/-- Outside collapses compose. -/
def trans (C : OutsideCollapse L₀ L₁) (C' : OutsideCollapse L₁ L) : OutsideCollapse L₀ L where
  left := C.left.trans C'.left
  right := C.right.trans C'.right
  crossings_eq := C.crossings_eq.trans C'.crossings_eq
  marks_iff m m' := (C'.marks_iff _ _).trans (C.marks_iff m m')
  retract_mem x x' h := C.retract_mem _ _ (C'.retract_mem x x' h)
  isBoundary_mem x hx := by
    obtain ⟨m, rfl⟩ := C'.isBoundary_mem x hx
    obtain ⟨u, hu⟩ := C.isBoundary_mem m (C'.left.retract_mark m ▸ C'.isBoundary_retract hx)
    exact ⟨u, congrArg C'.left.mark hu⟩
  arcs_iff j j' := (C'.arcs_iff _ _).trans (C.arcs_iff j j')
  mem_range_arc j j' h := by
    show j ∈ Set.range (C'.left.arc ∘ C.left.arc) ↔ j' ∈ Set.range (C'.right.arc ∘ C.right.arc)
    by_cases hj : j ∈ Set.range C'.left.arc
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨i', rfl⟩ := (C'.mem_range_arc _ _ h).1 ⟨i, rfl⟩
      rw [Set.range_comp, Set.range_comp, C'.left.injective_arc.mem_set_image,
        C'.right.injective_arc.mem_set_image]
      exact C.mem_range_arc i i' ((C'.arcs_iff i i').1 h)
    · exact iff_of_false (fun ⟨u, hu⟩ => hj ⟨_, hu⟩)
        fun ⟨u, hu⟩ => hj ((C'.mem_range_arc _ _ h).2 ⟨_, hu⟩)
  arcs_ne_none j hj := by
    by_cases h : j ∈ Set.range C'.left.arc
    · obtain ⟨i, rfl⟩ := h
      exact fun hn => C.arcs_ne_none i (fun ⟨u, hu⟩ => hj ⟨u, congrArg C'.left.arc hu⟩)
        ((C'.arcs_eq_none_iff i).1 hn)
    · exact C'.arcs_ne_none j h
  arcs_symm_ne_none j hj := by
    by_cases h : j ∈ Set.range C'.right.arc
    · obtain ⟨i, rfl⟩ := h
      exact fun hn => C.arcs_symm_ne_none i (fun ⟨u, hu⟩ => hj ⟨u, congrArg C'.right.arc hu⟩)
        ((C'.arcs_symm_eq_none_iff i).1 hn)
    · exact C'.arcs_symm_ne_none j h

/-- Where the marks with ends inside are kept on the second diagram along both collapses, so they
are along the composite. -/
lemma trans_isBoundary_mem_right (C : OutsideCollapse L₀ L₁) (C' : OutsideCollapse L₁ L)
    (hb : ∀ x, L₁.symm.IsBoundary x → x ∈ Set.range C.right.mark)
    (hb' : ∀ x, L.symm.IsBoundary x → x ∈ Set.range C'.right.mark)
    {x : L.marking'.InternalMark} (hx : L.symm.IsBoundary x) :
    x ∈ Set.range (C.trans C').right.mark := by
  obtain ⟨m, rfl⟩ := hb' x hx
  obtain ⟨u, hu⟩ := hb m (C'.right.retract_mark m ▸ C'.isBoundary_retract_right hx)
  exact ⟨u, congrArg C'.right.mark hu⟩

end DiagramMatching.OutsideCollapse

end Canon.LinkHomology.KhovanovRozansky

end
