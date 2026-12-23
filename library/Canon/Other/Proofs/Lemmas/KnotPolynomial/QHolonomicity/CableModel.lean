import Canon.Other.Proofs.Knot.Diagram.Cable

/-!
# A cable with a point at the start of every parallel

For each visit of a crossing and each parallel of its strand there are two extra points: a port,
where the parallel arrives from the visit before, and a start, joined to the port and followed by
the crossings of the grid. So every edge of the cable is cut where it runs between two grids, also
through the grids in which nothing is crossed.
-/

namespace Canon.QHolonomicity

variable (D : LinkDiagram) (j : D.Component → ℕ)

/-- A parallel at a visit. -/
abbrev Parallel : Type := Σ v : Fin D.numCrossings × Bool, Fin (D.strandCopies j v)

/-- The points of the model: port and start of each parallel at a visit, and the two ends of each
visit of the cable (`true` is where it is left). -/
abbrev ModelPoint : Type := (Parallel D j × Bool) ⊕ (D.CableVisit j × Bool)

variable {D j}

/-- The same parallel at the next visit. -/
def Parallel.next (q : Parallel D j) : Parallel D j :=
  ⟨D.nextVisit q.1, Fin.cast (congrArg j (D.componentAt_nextVisit q.1)).symm q.2⟩

/-- The same parallel at the visit before. -/
def Parallel.prev (q : Parallel D j) : Parallel D j :=
  ⟨D.nextVisit.symm q.1, Fin.cast (congrArg j
    ((congrArg D.componentAt (D.nextVisit.apply_symm_apply q.1).symm).trans
      (D.componentAt_nextVisit (D.nextVisit.symm q.1)))) q.2⟩

theorem Parallel.ext {q r : Parallel D j} (h : q.1 = r.1) (hk : (q.2 : ℕ) = r.2) : q = r := by
  obtain ⟨v, k⟩ := q
  obtain ⟨w, l⟩ := r
  obtain rfl : v = w := h
  obtain rfl : k = l := Fin.ext hk
  rfl

@[simp] theorem Parallel.next_prev (q : Parallel D j) : q.prev.next = q :=
  Parallel.ext (D.nextVisit.apply_symm_apply q.1) rfl

@[simp] theorem Parallel.prev_next (q : Parallel D j) : q.next.prev = q :=
  Parallel.ext (D.nextVisit.symm_apply_apply q.1) rfl

/-- The last point of a parallel at a visit: where it leaves the grid, or its start if it crosses
nothing. -/
def lastPoint (q : Parallel D j) : ModelPoint D j :=
  if h : 0 < D.crossedCopies j q.1 then
    .inr (⟨q.1, q.2, ⟨D.crossedCopies j q.1 - 1, by omega⟩⟩, true)
  else .inl (q, true)

/-- The edges between the points of the model. -/
def modelEdge : ModelPoint D j → ModelPoint D j
  | .inl (q, false) => lastPoint q.prev
  | .inl (q, true) =>
    if h : 0 < D.crossedCopies j q.1 then .inr (⟨q.1, q.2, ⟨0, h⟩⟩, false)
    else .inl (q.next, false)
  | .inr (a, false) =>
    if (a.2.2 : ℕ) = 0 then .inl (⟨a.1, a.2.1⟩, true)
    else .inr (⟨a.1, a.2.1, ⟨a.2.2 - 1, lt_of_le_of_lt (Nat.sub_le _ _) a.2.2.isLt⟩⟩, true)
  | .inr (a, true) =>
    if h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1 then
      .inr (⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩, false)
    else .inl (Parallel.next ⟨a.1, a.2.1⟩, false)

theorem modelEdge_involutive : Function.Involutive (modelEdge (D := D) (j := j)) := by
  rintro (⟨q, _ | _⟩ | ⟨⟨v, k, p⟩, _ | _⟩)
  · rw [show modelEdge (.inl (q, false)) = lastPoint q.prev from rfl, lastPoint]
    split_ifs with h
    · rw [modelEdge, dif_neg (by simp only; omega)]
      exact congrArg (fun r => Sum.inl (r, false)) (Parallel.next_prev q)
    · simp [modelEdge, h]
  · rw [modelEdge]
    split_ifs with h
    · simp [modelEdge]
    · simp [modelEdge, lastPoint, h]
  · rw [modelEdge]
    split_ifs with h
    · rw [modelEdge, dif_pos p.pos]
      exact congrArg (fun r => Sum.inr (r, false)) (D.cableVisit_ext j rfl rfl h.symm)
    · rw [modelEdge, dif_pos (by have := p.isLt; simp only at h ⊢; omega)]
      exact congrArg (fun r => Sum.inr (r, false))
        (D.cableVisit_ext j rfl rfl (by simp only at h ⊢; omega))
  · rw [modelEdge]
    split_ifs with h
    · simp [modelEdge]
    · rw [modelEdge, Parallel.prev_next, lastPoint, dif_pos p.pos]
      exact congrArg (fun r => Sum.inr (r, true))
        (D.cableVisit_ext j rfl rfl (by have := p.isLt; simp only at h ⊢; omega))

variable (D j)

/-- The slots of the cable as ends of its visits. -/
def slotPoint : Fin (D.cable j).numCrossings × Fin 4 ≃ D.CableVisit j × Bool :=
  (LinkDiagram.slotEquiv fun x => D.isPositive ((D.cableNumbering j).symm x).1).trans
    ((((D.cableNumbering j).symm.prodCongr (Equiv.refl Bool)).trans
      (D.cableVisitEquiv j)).prodCongr (Equiv.refl Bool))

/-- The pairing of the points in a state of the cable: port with start, and the smoothings. -/
def modelPairing (B : Finset (Fin (D.cable j).numCrossings)) : ModelPoint D j → ModelPoint D j
  | .inl (q, b) => .inl (q, !b)
  | .inr a => .inr (slotPoint D j ((D.cable j).smoothPartner B ((slotPoint D j).symm a)))

end Canon.QHolonomicity
