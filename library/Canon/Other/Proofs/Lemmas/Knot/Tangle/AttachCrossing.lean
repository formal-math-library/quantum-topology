import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.StripCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove

/-!
# A crossing attached at two ends

A code with a further crossing outside it at two of its ends: the strands that reach these ends run
through the crossing to the same ends of the new code.

## Main definitions

* `Canon.VirtualTangleDiagram.attachCrossing`: the code with the crossing attached.
-/

namespace Canon.VirtualTangleDiagram

open Sum Function ArcCode

variable {m : ℕ} (D : VirtualTangleDiagram m) (e : Fin 2 ↪ Fin m) (r : Fin 4) (p : Bool)

/-- The slot of an attached crossing towards the code it is attached to. -/
abbrev innerSlot (c : Fin 2) : Fin 4 := stripSlot r (innerEnd c)

/-- The slot of an attached crossing away from the code it is attached to. -/
abbrev outerSlot (c : Fin 2) : Fin 4 := stripSlot r (outerEnd c)

/-- A place of the code as a place beside the attached crossing: the two ends at which it is
attached become slots of the crossing. -/
def attachPlace :
    (Fin D.numCrossings × Fin 4) ⊕ Fin m → (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m
  | inl y => inl (y.1.castSucc, y.2)
  | inr i =>
    if i = e 0 then inl (Fin.last _, innerSlot r 0)
    else if i = e 1 then inl (Fin.last _, innerSlot r 1) else inr i

/-- The edges with the crossing attached. -/
def attachEdge :
    (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m → (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m
  | inl y =>
    Fin.lastCases
      (if y.2 = innerSlot r 0 then attachPlace D e r (D.edge (inr (e 0)))
        else if y.2 = innerSlot r 1 then attachPlace D e r (D.edge (inr (e 1)))
        else if y.2 = outerSlot r 0 then inr (e 0) else inr (e 1))
      (fun x => attachPlace D e r (D.edge (inl (x, y.2)))) y.1
  | inr i =>
    if i = e 0 then inl (Fin.last _, outerSlot r 0)
    else if i = e 1 then inl (Fin.last _, outerSlot r 1) else attachPlace D e r (D.edge (inr i))

variable {D e r}

theorem attachPlace_end (c : Fin 2) :
    attachPlace D e r (inr (e c)) = inl (Fin.last _, innerSlot r c) := by
  fin_cases c
  · exact if_pos rfl
  · exact (if_neg (e.injective.ne (by decide))).trans (if_pos rfl)

theorem attachPlace_of_ne {i : Fin m} (h : ∀ c, i ≠ e c) :
    attachPlace D e r (inr i) = inr i :=
  (if_neg (h 0)).trans (if_neg (h 1))

theorem attachEdge_innerSlot (c : Fin 2) :
    attachEdge D e r (inl (Fin.last _, innerSlot r c)) =
      attachPlace D e r (D.edge (inr (e c))) := by
  simp only [attachEdge, Fin.lastCases_last]
  fin_cases c
  · exact if_pos rfl
  · exact (if_neg (by revert r; decide)).trans (if_pos rfl)

theorem attachEdge_outerSlot (c : Fin 2) :
    attachEdge D e r (inl (Fin.last _, outerSlot r c)) = inr (e c) := by
  simp only [attachEdge, Fin.lastCases_last]
  fin_cases c
  · exact ((if_neg (by revert r; decide)).trans (if_neg (by revert r; decide))).trans (if_pos rfl)
  · exact ((if_neg (by revert r; decide)).trans (if_neg (by revert r; decide))).trans
      (if_neg (by revert r; decide))

theorem attachEdge_end (c : Fin 2) :
    attachEdge D e r (inr (e c)) = inl (Fin.last _, outerSlot r c) := by
  fin_cases c
  · exact if_pos rfl
  · exact (if_neg (e.injective.ne (by decide))).trans (if_pos rfl)

/-- A place of the code is joined to what its partner becomes. -/
theorem attachEdge_attachPlace (x : (Fin D.numCrossings × Fin 4) ⊕ Fin m) :
    attachEdge D e r (attachPlace D e r x) = attachPlace D e r (D.edge x) := by
  rcases x with y | i
  · simp [attachPlace, attachEdge]
  · by_cases h : ∃ c, i = e c
    · obtain ⟨c, rfl⟩ := h
      rw [attachPlace_end, attachEdge_innerSlot]
    · rw [not_exists] at h
      rw [attachPlace_of_ne h]
      exact (if_neg (h 0)).trans (if_neg (h 1))

/-- Every place is one of the code, an outer slot of the crossing or one of its two ends. -/
theorem exists_attachPlace (z : (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m) :
    (∃ x, z = attachPlace D e r x) ∨ ∃ c, z = inl (Fin.last _, outerSlot r c) ∨ z = inr (e c) := by
  rcases z with ⟨y, s⟩ | i
  · induction y using Fin.lastCases with
    | last =>
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ : (∃ c, s = innerSlot r c) ∨ ∃ c, s = outerSlot r c := by
        revert r s; decide
      exacts [.inl ⟨inr (e c), (attachPlace_end c).symm⟩, .inr ⟨c, .inl rfl⟩]
    | cast y => exact .inl ⟨inl (y, s), rfl⟩
  · by_cases h : ∃ c, i = e c
    exacts [.inr (h.imp fun c hc => .inr (congrArg inr hc)),
      .inl ⟨inr i, (attachPlace_of_ne (not_exists.1 h)).symm⟩]

theorem attachPlace_injective : Injective (attachPlace D e r) := by
  rintro (⟨y, s⟩ | i) (⟨y', s'⟩ | i') h
  · simp only [attachPlace, inl.injEq, Prod.mk.injEq, Fin.castSucc_inj] at h
    rw [h.1, h.2]
  · by_cases hi : ∃ c, i' = e c
    · obtain ⟨c, rfl⟩ := hi
      rw [attachPlace_end] at h
      exact absurd (congrArg Prod.fst (inl_injective h)) (Fin.castSucc_lt_last y).ne
    · rw [attachPlace_of_ne (not_exists.1 hi)] at h
      exact absurd h inl_ne_inr
  · by_cases hi : ∃ c, i = e c
    · obtain ⟨c, rfl⟩ := hi
      rw [attachPlace_end] at h
      exact absurd (congrArg Prod.fst (inl_injective h)).symm (Fin.castSucc_lt_last y').ne
    · rw [attachPlace_of_ne (not_exists.1 hi)] at h
      exact absurd h inr_ne_inl
  · by_cases hi : ∃ c, i = e c <;> by_cases hi' : ∃ c, i' = e c
    · obtain ⟨c, rfl⟩ := hi
      obtain ⟨c', rfl⟩ := hi'
      rw [attachPlace_end, attachPlace_end, inl.injEq, Prod.mk.injEq] at h
      rw [(show ∀ (r : Fin 4) c c', innerSlot r c = innerSlot r c' → c = c' by decide) r c c' h.2]
    · obtain ⟨c, rfl⟩ := hi
      rw [attachPlace_end, attachPlace_of_ne (not_exists.1 hi')] at h
      exact absurd h inl_ne_inr
    · obtain ⟨c', rfl⟩ := hi'
      rw [attachPlace_end, attachPlace_of_ne (not_exists.1 hi)] at h
      exact absurd h inr_ne_inl
    · exact congrArg inr (inr_injective ((attachPlace_of_ne (not_exists.1 hi)).symm.trans
        (h.trans (attachPlace_of_ne (not_exists.1 hi')))))

theorem attachEdge_attachEdge (z : (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m) :
    attachEdge D e r (attachEdge D e r z) = z := by
  obtain ⟨x, rfl⟩ | ⟨c, rfl | rfl⟩ := exists_attachPlace (D := D) (e := e) (r := r) z
  · rw [attachEdge_attachPlace, attachEdge_attachPlace, D.edge_edge]
  · rw [attachEdge_outerSlot, attachEdge_end]
  · rw [attachEdge_end, attachEdge_outerSlot]

theorem attachEdge_ne (z : (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m) :
    attachEdge D e r z ≠ z := by
  obtain ⟨x, rfl⟩ | ⟨c, rfl | rfl⟩ := exists_attachPlace (D := D) (e := e) (r := r) z
  · rw [attachEdge_attachPlace]
    exact fun h => D.edge_ne x (attachPlace_injective h)
  · rw [attachEdge_outerSlot]
    exact inr_ne_inl
  · rw [attachEdge_end]
    exact inl_ne_inr

variable (D e r)

/-- The directions at the ends of a code with a crossing attached. -/
def attachDirs (i : Fin m) : Bool :=
  if i = e 0 then !slotLeaves p (outerSlot r 0)
  else if i = e 1 then !slotLeaves p (outerSlot r 1) else D.isInward i

/-- The code with a crossing of sign `p` outside it at the ends `e`, the slot `r` at the first
outer end, for strands that agree in direction. The attached crossing comes last. -/
def attachCrossing (h : ∀ c, D.isInward (e c) = slotLeaves p (innerSlot r c)) :
    VirtualTangleDiagram m where
  numCrossings := D.numCrossings + 1
  numFreeCircles := D.numFreeCircles
  edge := Involutive.toPerm (attachEdge D e r) attachEdge_attachEdge
  edge_edge := attachEdge_attachEdge
  edge_ne := attachEdge_ne
  isPositive := Fin.snoc D.isPositive p
  isInward := attachDirs D e r p
  edge_outgoing z := by
    set leaves : (Fin (D.numCrossings + 1) × Fin 4) ⊕ Fin m → Bool :=
      Sum.elim (fun y => slotLeaves (Fin.snoc (α := fun _ => Bool) D.isPositive p y.1) y.2)
        (attachDirs D e r p)
    show leaves (attachEdge D e r z) = !leaves z
    have key : ∀ x, leaves (attachPlace D e r x) =
        Sum.elim (fun y => slotLeaves (D.isPositive y.1) y.2) D.isInward x := by
      rintro (⟨y, s⟩ | i)
      · simp [leaves, attachPlace]
      · by_cases hi : ∃ c, i = e c
        · obtain ⟨c, rfl⟩ := hi
          rw [attachPlace_end]
          simp [leaves, h c]
        · rw [attachPlace_of_ne (not_exists.1 hi)]
          exact (if_neg (not_exists.1 hi 0)).trans (if_neg (not_exists.1 hi 1))
    have hout : ∀ c, leaves (inr (e c)) = !leaves (inl (Fin.last _, outerSlot r c)) := fun c => by
      simp only [leaves, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, attachDirs]
      fin_cases c
      · exact if_pos rfl
      · exact (if_neg (e.injective.ne (by decide))).trans (if_pos rfl)
    obtain ⟨x, rfl⟩ | ⟨c, rfl | rfl⟩ := exists_attachPlace (D := D) (e := e) (r := r) z
    · rw [attachEdge_attachPlace, key, key]
      exact D.edge_outgoing x
    · rw [attachEdge_outerSlot, hout]
    · rw [attachEdge_end, hout, Bool.not_not]

end Canon.VirtualTangleDiagram
