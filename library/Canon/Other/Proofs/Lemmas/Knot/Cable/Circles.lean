import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableLoops

/-!
# The all-`A` circles of an arbitrary cable

In the all-`A` state of a cable every circle either passes straight through the grid of some
crossing, which at a crossing of `a` parallels with `b` happens at most `|a - b|` times, or follows
a circle of the all-`A` state of the diagram, and then meets each of its edges. So the circles are
at most `∑ |a - b|` plus, for each circle of the diagram, the number of parallels over any one of
its slots.
-/

open Finset

noncomputable section

namespace Canon.LinkDiagram

open QHolonomicity

variable (D : LinkDiagram)

/-- The visit at whose entry the edge at a slot ends. -/
def inVisit (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  if D.isOutgoing x then D.nextVisit (D.visitOfSlot x) else D.visitOfSlot x

/-- The two ends of an edge lead to one visit. -/
theorem inVisit_edge (x : Fin D.numCrossings × Fin 4) : D.inVisit (D.edge x) = D.inVisit x := by
  have key : ∀ z, D.isOutgoing z = true → D.nextVisit (D.visitOfSlot z) = D.visitOfSlot (D.edge z) :=
    fun z hz => congrArg (fun w => D.visitOfSlot (D.edge w)) (D.outSlot_visitOfSlot hz)
  cases h : D.isOutgoing x
  · have he : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, h]; rfl
    rw [inVisit, inVisit, if_pos he, h, key _ he, D.edge_edge]
    rfl
  · have he : D.isOutgoing (D.edge x) = false := by rw [isOutgoing_edge, h]; rfl
    rw [inVisit, inVisit, he, if_pos h, key _ h]
    rfl

/-- The slot by which a visit is entered leads to that visit. -/
theorem inVisit_inSlot (v : Fin D.numCrossings × Bool) :
    D.inVisit (v.1, D.inSlot v.1 v.2) = v := by
  rw [inVisit, D.isOutgoing_inSlot, D.visitOfSlot_inSlot]
  rfl

/-- The visit to which a slot leads is on the component of the slot. -/
theorem componentAt_inVisit (x : Fin D.numCrossings × Fin 4) :
    D.componentAt (D.inVisit x) = D.componentOf x := by
  rw [inVisit]
  split_ifs
  · rw [componentAt_nextVisit, componentAt_visitOfSlot]
  · rw [componentAt_visitOfSlot]

variable {D} {j : D.Component → ℕ} {c : Fin D.numCrossings}

/-- The visit of the cable on the upper parallel in row `r` where it meets the lower one in
column `a`. -/
def cableUpperVisit (a : Fin (D.strandCopies j (c, false))) (r : Fin (D.strandCopies j (c, true))) :
    D.CableVisit j :=
  ⟨(c, true), (D.crossingOrder c false).symm r, D.crossingOrder c true a⟩

/-- The south end at the crossing in column `a` and row `r` of a grid. -/
def southPoint (a : Fin (D.strandCopies j (c, false))) (r : Fin (D.strandCopies j (c, true))) :
    ModelPoint D j :=
  .inr (⟨(c, false), a, r⟩, false)

/-- The north end at the crossing in column `a` and row `r` of a grid. -/
def northPoint (a : Fin (D.strandCopies j (c, false))) (r : Fin (D.strandCopies j (c, true))) :
    ModelPoint D j :=
  .inr (⟨(c, false), a, r⟩, true)

/-- The east end at the crossing in column `a` and row `r` of a grid. -/
def eastPoint (a : Fin (D.strandCopies j (c, false))) (r : Fin (D.strandCopies j (c, true))) :
    ModelPoint D j :=
  .inr (cableUpperVisit a r, D.isPositive c)

/-- The west end at the crossing in column `a` and row `r` of a grid. -/
def westPoint (a : Fin (D.strandCopies j (c, false))) (r : Fin (D.strandCopies j (c, true))) :
    ModelPoint D j :=
  .inr (cableUpperVisit a r, !D.isPositive c)

/-- The south port of the lower parallel in column `a`. -/
def southPort (a : Fin (D.strandCopies j (c, false))) : Parallel D j := ⟨(c, false), a⟩

/-- The north port of the lower parallel in column `a`. -/
def northPort (a : Fin (D.strandCopies j (c, false))) : Parallel D j :=
  Parallel.next ⟨(c, false), a⟩

/-- The east port of the upper parallel in row `r`. -/
def eastPort (r : Fin (D.strandCopies j (c, true))) : Parallel D j :=
  if D.isPositive c then Parallel.next ⟨(c, true), (D.crossingOrder c false).symm r⟩
  else ⟨(c, true), (D.crossingOrder c false).symm r⟩

/-- The west port of the upper parallel in row `r`. -/
def westPort (r : Fin (D.strandCopies j (c, true))) : Parallel D j :=
  if D.isPositive c then ⟨(c, true), (D.crossingOrder c false).symm r⟩
  else Parallel.next ⟨(c, true), (D.crossingOrder c false).symm r⟩

theorem fst_southPort (a : Fin (D.strandCopies j (c, false))) :
    (southPort a).1 = D.inVisit (c, 0) := by
  simp [southPort, inVisit, isOutgoing, visitOfSlot]

theorem fst_northPort (a : Fin (D.strandCopies j (c, false))) :
    (northPort a).1 = D.inVisit (c, 2) := by
  simp [northPort, Parallel.next, inVisit, isOutgoing, visitOfSlot]

theorem fst_eastPort (r : Fin (D.strandCopies j (c, true))) :
    (eastPort r).1 = D.inVisit (c, 1) := by
  cases h : D.isPositive c <;>
    simp [eastPort, Parallel.next, inVisit, isOutgoing, visitOfSlot, h]

theorem fst_westPort (r : Fin (D.strandCopies j (c, true))) :
    (westPort r).1 = D.inVisit (c, 3) := by
  cases h : D.isPositive c <;>
    simp [westPort, Parallel.next, inVisit, isOutgoing, visitOfSlot, h]

/-- Every parallel over the south edge is a south port. -/
theorem exists_southPort_eq {p : Parallel D j} (hp : p.1 = D.inVisit (c, 0)) :
    ∃ a, southPort (c := c) a = p := by
  obtain ⟨v, k⟩ := p
  obtain rfl : v = (c, false) := hp.trans (by simp [inVisit, isOutgoing, visitOfSlot])
  exact ⟨k, rfl⟩

/-- Every parallel over the north edge is a north port. -/
theorem exists_northPort_eq {p : Parallel D j} (hp : p.1 = D.inVisit (c, 2)) :
    ∃ a, northPort (c := c) a = p := by
  obtain ⟨v, k⟩ := p
  obtain rfl : v = D.nextVisit (c, false) := hp.trans (by simp [inVisit, isOutgoing, visitOfSlot])
  exact ⟨Fin.cast (congrArg j (D.componentAt_nextVisit (c, false))) k, Parallel.ext rfl rfl⟩

/-- Every parallel over the east edge is an east port. -/
theorem exists_eastPort_eq {p : Parallel D j} (hp : p.1 = D.inVisit (c, 1)) :
    ∃ r, eastPort (c := c) r = p := by
  obtain ⟨v, k⟩ := p
  cases h : D.isPositive c
  · obtain rfl : v = (c, true) := hp.trans (by simp [inVisit, isOutgoing, visitOfSlot, h])
    exact ⟨D.crossingOrder c false k, by simp [eastPort, h]⟩
  · obtain rfl : v = D.nextVisit (c, true) :=
      hp.trans (by simp [inVisit, isOutgoing, visitOfSlot, h])
    refine ⟨D.crossingOrder c false (Fin.cast (congrArg j (D.componentAt_nextVisit (c, true))) k),
      ?_⟩
    rw [eastPort, if_pos h, Equiv.symm_apply_apply]
    exact Parallel.ext rfl rfl

/-- Every parallel over the west edge is a west port. -/
theorem exists_westPort_eq {p : Parallel D j} (hp : p.1 = D.inVisit (c, 3)) :
    ∃ r, westPort (c := c) r = p := by
  obtain ⟨v, k⟩ := p
  cases h : D.isPositive c
  · obtain rfl : v = D.nextVisit (c, true) :=
      hp.trans (by simp [inVisit, isOutgoing, visitOfSlot, h])
    refine ⟨D.crossingOrder c false (Fin.cast (congrArg j (D.componentAt_nextVisit (c, true))) k),
      ?_⟩
    rw [westPort, h, if_neg (by simp), Equiv.symm_apply_apply]
    exact Parallel.ext rfl rfl
  · obtain rfl : v = (c, true) := hp.trans (by simp [inVisit, isOutgoing, visitOfSlot, h])
    exact ⟨D.crossingOrder c false k, by simp [westPort, h]⟩

/-- The place of a column among those that an upper parallel meets. -/
theorem val_cableUpperVisit (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) :
    ((cableUpperVisit a r).2.2 : ℕ) =
      if D.isPositive c then (a : ℕ) else D.strandCopies j (c, false) - (a + 1) := by
  show ((D.crossingOrder c true a : Fin _) : ℕ) = _
  cases h : D.isPositive c
  · rw [crossingOrder, if_neg (by simp [h]), if_neg (by simp)]
    exact Fin.val_rev a
  · simp [crossingOrder, h]

/-- The slots of a crossing of the cable in the model. -/
theorem slotPoint_cableNumbering (a : Fin (D.strandCopies j (c, false)))
    (b : Fin (D.strandCopies j (c, true))) (s : Fin 4) :
    slotPoint D j (D.cableNumbering j ⟨c, a, b⟩, s) =
      (D.cableVisitEquiv j (⟨c, a, b⟩, decide (s = 1 ∨ s = 3)),
        ![false, D.isPositive c, true, !D.isPositive c] s) := by
  have hx := Equiv.symm_apply_apply (D.cableNumbering j) (⟨c, a, b⟩ : D.CableCrossing j)
  show (D.cableVisitEquiv j ((D.cableNumbering j).symm (D.cableNumbering j ⟨c, a, b⟩),
      decide (s = 1 ∨ s = 3)),
    ![false, D.isPositive ((D.cableNumbering j).symm (D.cableNumbering j ⟨c, a, b⟩)).1, true,
      !D.isPositive ((D.cableNumbering j).symm (D.cableNumbering j ⟨c, a, b⟩)).1] s) = _
  rw [hx]

/-- The `A`-smoothing joins south to east. -/
theorem rel_south_east (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) : (modelSetoid D j ∅) (southPoint a r) (eastPoint a r) := by
  refine .rel _ _ (Or.inr ?_)
  let b := (D.crossingOrder c false).symm r
  have h0 : slotPoint D j (D.cableNumbering j ⟨c, a, b⟩, 0) = (⟨(c, false), a, r⟩, false) := by
    rw [slotPoint_cableNumbering]
    simp [cableVisitEquiv, b]
    exact Prod.ext rfl (Equiv.apply_symm_apply (D.crossingOrder c false) r)
  have h1 : slotPoint D j (D.cableNumbering j ⟨c, a, b⟩, 1) =
      (cableUpperVisit a r, D.isPositive c) := by
    rw [slotPoint_cableNumbering]
    simp [cableVisitEquiv, cableUpperVisit, b]
  rw [southPoint, eastPoint, modelPairing, ← h0, Equiv.symm_apply_apply, ← h1]
  rfl

/-- The `A`-smoothing joins north to west. -/
theorem rel_north_west (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) : (modelSetoid D j ∅) (northPoint a r) (westPoint a r) := by
  refine .rel _ _ (Or.inr ?_)
  let b := (D.crossingOrder c false).symm r
  have h2 : slotPoint D j (D.cableNumbering j ⟨c, a, b⟩, 2) = (⟨(c, false), a, r⟩, true) := by
    rw [slotPoint_cableNumbering]
    simp [cableVisitEquiv, b]
    exact Prod.ext rfl (Equiv.apply_symm_apply (D.crossingOrder c false) r)
  have h3 : slotPoint D j (D.cableNumbering j ⟨c, a, b⟩, 3) =
      (cableUpperVisit a r, !D.isPositive c) := by
    rw [slotPoint_cableNumbering]
    simp [cableVisitEquiv, cableUpperVisit, b]
  rw [northPoint, westPoint, modelPairing, ← h2, Equiv.symm_apply_apply, ← h3]
  rfl

/-- The edge from one row of a grid to the next. -/
theorem rel_north_south (a : Fin (D.strandCopies j (c, false)))
    {r r' : Fin (D.strandCopies j (c, true))} (hr : (r : ℕ) + 1 = r') :
    (modelSetoid D j ∅) (northPoint a r) (southPoint a r') := by
  refine .rel _ _ (Or.inl ?_)
  have h : (r : ℕ) + 1 < D.crossedCopies j (c, false) := hr ▸ r'.isLt
  rw [northPoint, southPoint, modelEdge, dif_pos h]
  exact congrArg (fun v => Sum.inr (v, false)) (D.cableVisit_ext j rfl rfl hr)

/-- The edge from one column of a grid to the next. -/
theorem rel_east_west {a a' : Fin (D.strandCopies j (c, false))} (ha : (a : ℕ) + 1 = a')
    (r : Fin (D.strandCopies j (c, true))) : (modelSetoid D j ∅) (eastPoint a r) (westPoint a' r) := by
  have hcross : ∀ a, D.crossedCopies j (cableUpperVisit (c := c) a r).1 = D.strandCopies j (c, false) :=
    fun _ => rfl
  have hv : ∀ a, ((cableUpperVisit (c := c) a r).2.1 : ℕ) = ((D.crossingOrder c false).symm r : ℕ) :=
    fun _ => rfl
  have := a'.isLt
  cases h : D.isPositive c
  · refine .symm _ _ (.rel _ _ (Or.inl ?_))
    simp only [eastPoint, westPoint, h, Bool.not_false, modelEdge]
    rw [dif_pos (lt_of_lt_of_eq (by rw [val_cableUpperVisit, h, if_neg (by simp)]; omega) (hcross a').symm)]
    refine congrArg (fun v => Sum.inr (v, false)) (D.cableVisit_ext j rfl (by simp only [hv]) ?_)
    simp only [val_cableUpperVisit, h, Bool.false_eq_true, if_false]
    omega
  · refine .rel _ _ (Or.inl ?_)
    simp only [eastPoint, westPoint, h, Bool.not_true, modelEdge]
    rw [dif_pos (lt_of_lt_of_eq (by rw [val_cableUpperVisit, h, if_pos rfl]; omega) (hcross a).symm)]
    refine congrArg (fun v => Sum.inr (v, false)) (D.cableVisit_ext j rfl (by simp only [hv]) ?_)
    simp only [val_cableUpperVisit, h, if_true, ha]

/-- A parallel enters its grid at its first visit there. -/
theorem rel_port_enter (q : Parallel D j) (p : Fin (D.crossedCopies j q.1)) (hp : (p : ℕ) = 0) :
    (modelSetoid D j ∅) (.inl (q, false)) (.inr (⟨q.1, q.2, p⟩, false)) := by
  refine .trans _ (.inl (q, true)) _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl ?_))
  rw [modelEdge, dif_pos p.pos]
  exact congrArg (fun v => Sum.inr (v, false)) (D.cableVisit_ext j rfl rfl hp.symm)

/-- A parallel leaves its grid from its last visit there. -/
theorem rel_port_leave (q : Parallel D j) (p : Fin (D.crossedCopies j q.1))
    (hp : (p : ℕ) + 1 = D.crossedCopies j q.1) :
    (modelSetoid D j ∅) (.inl (q.next, false)) (.inr (⟨q.1, q.2, p⟩, true)) := by
  refine .symm _ _ (.rel _ _ (Or.inl ?_))
  rw [modelEdge, dif_neg (by simp only; omega)]

/-- The south port is joined to the first south end of its column. -/
theorem rel_southPort (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) (hr : (r : ℕ) = 0) :
    (modelSetoid D j ∅) (.inl (southPort a, false)) (southPoint a r) :=
  rel_port_enter (southPort a) r hr

/-- The north port is joined to the last north end of its column. -/
theorem rel_northPort (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) (hr : (r : ℕ) + 1 = D.strandCopies j (c, true)) :
    (modelSetoid D j ∅) (.inl (northPort a, false)) (northPoint a r) :=
  rel_port_leave ⟨(c, false), a⟩ r hr

/-- The east port is joined to the last east end of its row. -/
theorem rel_eastPort (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) (ha : (a : ℕ) + 1 = D.strandCopies j (c, false)) :
    (modelSetoid D j ∅) (.inl (eastPort r, false)) (eastPoint a r) := by
  cases h : D.isPositive c
  · simp only [eastPort, eastPoint, h, Bool.false_eq_true, if_false]
    refine rel_port_enter ⟨(c, true), _⟩ (cableUpperVisit a r).2.2 ?_
    rw [val_cableUpperVisit, h, if_neg (by simp)]
    omega
  · simp only [eastPort, eastPoint, h, if_true]
    refine rel_port_leave ⟨(c, true), _⟩ (cableUpperVisit a r).2.2 ?_
    rw [val_cableUpperVisit, h, if_pos rfl]
    exact ha

/-- The west port is joined to the first west end of its row. -/
theorem rel_westPort (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) (ha : (a : ℕ) = 0) :
    (modelSetoid D j ∅) (.inl (westPort r, false)) (westPoint a r) := by
  cases h : D.isPositive c
  · simp only [westPort, westPoint, h, Bool.not_false, Bool.false_eq_true, if_false]
    refine rel_port_leave ⟨(c, true), _⟩ (cableUpperVisit a r).2.2 ?_
    have := a.isLt
    rw [val_cableUpperVisit, h, if_neg (by simp)]
    show D.strandCopies j (c, false) - ((a : ℕ) + 1) + 1 = D.strandCopies j (c, false)
    omega
  · simp only [westPort, westPoint, h, Bool.not_true, if_true]
    refine rel_port_enter ⟨(c, true), _⟩ (cableUpperVisit a r).2.2 ?_
    rw [val_cableUpperVisit, h, if_pos rfl]
    exact ha

/-- Along a diagonal of a grid the south ends are on one circle. -/
theorem rel_diagonal {c : Fin D.numCrossings} : ∀ (k : ℕ) {a a' : Fin (D.strandCopies j (c, false))}
    {r r' : Fin (D.strandCopies j (c, true))}, (a : ℕ) + k = a' → (r : ℕ) + k = r' →
      (modelSetoid D j ∅) (southPoint a r) (southPoint a' r')
  | 0, a, a', r, r', ha, hr => by
    obtain rfl : a = a' := Fin.ext ha
    obtain rfl : r = r' := Fin.ext hr
    exact Setoid.refl' _ _
  | k + 1, a, a', r, r', ha, hr => by
    let a₁ : Fin (D.strandCopies j (c, false)) := ⟨a + 1, by omega⟩
    let r₁ : Fin (D.strandCopies j (c, true)) := ⟨r + 1, by omega⟩
    refine Setoid.trans' _ (rel_south_east a r) (Setoid.trans' _ (rel_east_west (a' := a₁) rfl r) ?_)
    refine Setoid.trans' _ (Setoid.symm' _ (rel_north_west a₁ r)) ?_
    refine Setoid.trans' _ (rel_north_south a₁ (r' := r₁) rfl) ?_
    exact rel_diagonal k (by simp [a₁]; omega) (by simp [r₁]; omega)

/-- The turn at the corner between south and east. -/
theorem rel_southPort_eastPort (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true)))
    (h : (a : ℕ) + r + 1 = D.strandCopies j (c, false)) :
    (modelSetoid D j ∅) (.inl (southPort a, false)) (.inl (eastPort r, false)) := by
  let r₀ : Fin (D.strandCopies j (c, true)) := ⟨0, r.pos⟩
  let a' : Fin (D.strandCopies j (c, false)) := ⟨a + r, by omega⟩
  refine Setoid.trans' _ (rel_southPort a r₀ rfl) ?_
  refine Setoid.trans' _ (rel_diagonal r (a' := a') (r' := r) rfl (by simp [r₀])) ?_
  exact Setoid.trans' _ (rel_south_east a' r) (Setoid.symm' _ (rel_eastPort a' r h))

/-- The turn at the corner between north and west. -/
theorem rel_northPort_westPort (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true)))
    (h : (a : ℕ) + r + 1 = D.strandCopies j (c, true)) :
    (modelSetoid D j ∅) (.inl (northPort a, false)) (.inl (westPort r, false)) := by
  let B := D.strandCopies j (c, true)
  let r' : Fin B := ⟨B - 1, by omega⟩
  let a₀ : Fin (D.strandCopies j (c, false)) := ⟨0, a.pos⟩
  refine Setoid.trans' _ (rel_northPort a r' (by simp [r', B]; omega)) ?_
  refine Setoid.trans' _ ?_ (Setoid.symm' _ (rel_westPort a₀ r rfl))
  refine Setoid.trans' _ ?_ (rel_north_west a₀ r)
  by_cases ha : (a : ℕ) = 0
  · rw [show a = a₀ from Fin.ext ha, show r' = r from Fin.ext (by simp [r', B]; omega)]
  · let r₁ : Fin B := ⟨r + 1, by omega⟩
    let a₁ : Fin (D.strandCopies j (c, false)) := ⟨a - 1, by omega⟩
    refine Setoid.symm' _ (Setoid.trans' _ (rel_north_south a₀ (r' := r₁) rfl) ?_)
    refine Setoid.trans' _ (rel_diagonal (a' := a₁) (r' := r') ((a : ℕ) - 1)
      (by simp [a₀, a₁]) (by simp [r₁, r', B]; omega)) ?_
    refine Setoid.trans' _ (rel_south_east a₁ r') ?_
    refine Setoid.trans' _ (rel_east_west (a' := a) (by simp [a₁]; omega) r') ?_
    exact Setoid.symm' _ (rel_north_west a r')

/-- A parallel that passes straight from south to north. -/
theorem rel_southPort_northPort (a a' : Fin (D.strandCopies j (c, false)))
    (h : (a : ℕ) + D.strandCopies j (c, true) = a') :
    (modelSetoid D j ∅) (.inl (southPort a, false)) (.inl (northPort a', false)) := by
  let B := D.strandCopies j (c, true)
  rcases Nat.eq_zero_or_pos B with hB | hB
  · obtain rfl : a = a' := Fin.ext (by simp only [B] at hB; omega)
    exact modelSetoid_next (q := southPort a) hB
  · let r₀ : Fin B := ⟨0, hB⟩
    let r' : Fin B := ⟨B - 1, by omega⟩
    let a₁ : Fin (D.strandCopies j (c, false)) := ⟨a + (B - 1), by omega⟩
    refine Setoid.trans' _ (rel_southPort a r₀ rfl) ?_
    refine Setoid.trans' _ (rel_diagonal (a' := a₁) (r' := r') (B - 1) rfl (by simp [r₀, r'])) ?_
    refine Setoid.trans' _ (rel_south_east a₁ r') ?_
    refine Setoid.trans' _ (rel_east_west (a' := a') (by simp [a₁, B]; omega) r') ?_
    exact Setoid.trans' _ (Setoid.symm' _ (rel_north_west a' r'))
      (Setoid.symm' _ (rel_northPort a' r' (by simp [r', B]; omega)))

/-- A parallel that passes straight from west to east. -/
theorem rel_westPort_eastPort (r r' : Fin (D.strandCopies j (c, true)))
    (h : (r : ℕ) + D.strandCopies j (c, false) = r') :
    (modelSetoid D j ∅) (.inl (westPort r, false)) (.inl (eastPort r', false)) := by
  let A := D.strandCopies j (c, false)
  rcases Nat.eq_zero_or_pos A with hA | hA
  · obtain rfl : r = r' := Fin.ext (by simp only [A] at hA; omega)
    cases hp : D.isPositive c
    · simp only [westPort, eastPort, hp, Bool.false_eq_true, if_false]
      exact Setoid.symm' _ (modelSetoid_next (q := ⟨(c, true), _⟩) hA)
    · simp only [westPort, eastPort, hp, if_true]
      exact modelSetoid_next (q := ⟨(c, true), _⟩) hA
  · let a₀ : Fin A := ⟨0, hA⟩
    let a' : Fin A := ⟨A - 1, by omega⟩
    let r₁ : Fin (D.strandCopies j (c, true)) := ⟨r + 1, by omega⟩
    refine Setoid.trans' _ (rel_westPort a₀ r rfl) ?_
    refine Setoid.trans' _ (Setoid.symm' _ (rel_north_west a₀ r)) ?_
    refine Setoid.trans' _ (rel_north_south a₀ (r' := r₁) rfl) ?_
    refine Setoid.trans' _ (rel_diagonal (a' := a') (r' := r') (A - 1) (by simp [a₀, a'])
      (by simp [r₁, A]; omega)) ?_
    exact Setoid.trans' _ (rel_south_east a' r')
      (Setoid.symm' _ (rel_eastPort a' r' (by simp [a', A]; omega)))

/-- Every end inside a grid is on the circle of a port. -/
theorem exists_rel_port_south (a : Fin (D.strandCopies j (c, false)))
    (r : Fin (D.strandCopies j (c, true))) :
    ∃ p : Parallel D j, (modelSetoid D j ∅) (.inl (p, false)) (southPoint a r) := by
  by_cases h : (r : ℕ) ≤ a
  · exact ⟨southPort ⟨a - r, by omega⟩, Setoid.trans' _ (rel_southPort _ ⟨0, r.pos⟩ rfl)
      (rel_diagonal r (by simp; omega) (by simp))⟩
  · let a₀ : Fin (D.strandCopies j (c, false)) := ⟨0, a.pos⟩
    let r₀ : Fin (D.strandCopies j (c, true)) := ⟨r - a - 1, by omega⟩
    let r₁ : Fin (D.strandCopies j (c, true)) := ⟨r - a, by omega⟩
    refine ⟨westPort r₀, Setoid.trans' _ (rel_westPort a₀ r₀ rfl) ?_⟩
    refine Setoid.trans' _ (Setoid.symm' _ (rel_north_west a₀ r₀)) ?_
    refine Setoid.trans' _ (rel_north_south a₀ (r' := r₁) (by simp [r₀, r₁]; omega)) ?_
    exact rel_diagonal a (by simp [a₀]) (by simp [r₁]; omega)

/-- Every point of the model is on the circle of a port. -/
theorem exists_rel_port (z : ModelPoint D j) :
    ∃ p : Parallel D j, (modelSetoid D j ∅) (.inl (p, false)) z := by
  obtain ⟨q, b⟩ | ⟨⟨v, k, p⟩, o⟩ := z
  · refine ⟨q, ?_⟩
    cases b
    · exact Setoid.refl' _ _
    · exact .rel _ _ (Or.inr rfl)
  · obtain ⟨c, u⟩ := v
    have north : ∀ (a : Fin (D.strandCopies j (c, false))) (r : Fin (D.strandCopies j (c, true))),
        ∃ p : Parallel D j, (modelSetoid D j ∅) (.inl (p, false)) (northPoint a r) := by
      intro a r
      by_cases h : (r : ℕ) + 1 = D.strandCopies j (c, true)
      · exact ⟨_, rel_northPort a r h⟩
      · let r₁ : Fin (D.strandCopies j (c, true)) := ⟨r + 1, by omega⟩
        obtain ⟨p, hp⟩ := exists_rel_port_south a r₁
        exact ⟨p, Setoid.trans' _ hp (Setoid.symm' _ (rel_north_south a rfl))⟩
    cases u
    · cases o
      · exact exists_rel_port_south k p
      · exact north k p
    · obtain ⟨a, rfl⟩ := (D.crossingOrder c true).surjective p
      obtain ⟨r, rfl⟩ := (D.crossingOrder c false).symm.surjective k
      by_cases ho : o = D.isPositive c
      · subst ho
        obtain ⟨q, hq⟩ := exists_rel_port_south a r
        exact ⟨q, Setoid.trans' _ hq (rel_south_east a r)⟩
      · obtain rfl : o = !D.isPositive c := by revert ho; cases o <;> cases D.isPositive c <;> simp
        obtain ⟨q, hq⟩ := north a r
        exact ⟨q, Setoid.trans' _ hq (rel_north_west a r)⟩

variable (D j)

/-- The indices of the circles that may pass straight through a grid. -/
abbrev ThroughIndex : Type :=
  Σ c : Fin D.numCrossings,
    Fin (D.strandCopies j (c, false) - D.strandCopies j (c, true)) ⊕
      Fin (D.strandCopies j (c, true) - D.strandCopies j (c, false))

variable {D j}

/-- A port on each circle that passes straight through a grid. -/
def throughPort : ThroughIndex D j → Parallel D j
  | ⟨_, .inl a⟩ => southPort ⟨a, lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩
  | ⟨c, .inr r⟩ =>
    eastPort (c := c) ⟨D.strandCopies j (c, false) + r, by have := r.isLt; omega⟩

/-- A circle of the cable without straight passages runs over every slot of a circle of the
diagram over one of whose slots it runs. -/
theorem meets_iff_of_stateSetoid {Q : Quotient (modelSetoid D j ∅)}
    (hQ : ∀ t, Quotient.mk'' (Sum.inl (throughPort t, false)) ≠ Q)
    {x y : Fin D.numCrossings × Fin 4} (h : D.stateSetoid ∅ x y) :
    (∃ p : Parallel D j, p.1 = D.inVisit x ∧ Quotient.mk'' (Sum.inl (p, false)) = Q) ↔
      ∃ p : Parallel D j, p.1 = D.inVisit y ∧ Quotient.mk'' (Sum.inl (p, false)) = Q := by
  have turn : ∀ x : Fin D.numCrossings × Fin 4,
      (∃ p : Parallel D j, p.1 = D.inVisit x ∧ Quotient.mk'' (Sum.inl (p, false)) = Q) →
      ∃ p : Parallel D j, p.1 = D.inVisit (D.smoothPartner ∅ x) ∧
        Quotient.mk'' (Sum.inl (p, false)) = Q := by
    rintro ⟨c, s⟩ ⟨p, hp, hpQ⟩
    have next : ∀ (q : Parallel D j), (modelSetoid D j ∅) (.inl (p, false)) (.inl (q, false)) →
        Quotient.mk'' (Sum.inl (q, false)) = Q := fun q hq => (Quotient.sound' hq).symm.trans hpQ
    simp only [UnorientedDiagram.smoothPartner, Finset.notMem_empty, if_false]
    fin_cases s
    · obtain ⟨a, rfl⟩ := exists_southPort_eq hp
      have ha : D.strandCopies j (c, false) ≤ a + D.strandCopies j (c, true) := by
        by_contra hlt
        exact hQ ⟨c, .inl ⟨a, by omega⟩⟩ hpQ
      let r : Fin (D.strandCopies j (c, true)) :=
        ⟨D.strandCopies j (c, false) - a - 1, by omega⟩
      exact ⟨eastPort r, fst_eastPort r,
        next _ (rel_southPort_eastPort a r (by simp [r]; omega))⟩
    · obtain ⟨r, rfl⟩ := exists_eastPort_eq hp
      have hr : (r : ℕ) < D.strandCopies j (c, false) := by
        by_contra hge
        have hlt := r.isLt
        refine hQ ⟨c, .inr ⟨r - D.strandCopies j (c, false), by omega⟩⟩ (Eq.trans ?_ hpQ)
        have he : (⟨D.strandCopies j (c, false) + (r - D.strandCopies j (c, false)), by omega⟩ :
            Fin (D.strandCopies j (c, true))) = r := Fin.ext (by simp; omega)
        exact congrArg (fun z => Quotient.mk'' (Sum.inl (eastPort z, false))) he
      let a : Fin (D.strandCopies j (c, false)) :=
        ⟨D.strandCopies j (c, false) - r - 1, by omega⟩
      exact ⟨southPort a, fst_southPort a,
        next _ (Setoid.symm' _ (rel_southPort_eastPort a r (by simp [a]; omega)))⟩
    · obtain ⟨a, rfl⟩ := exists_northPort_eq hp
      have ha : (a : ℕ) < D.strandCopies j (c, true) := by
        by_contra hge
        let a₀ : Fin (D.strandCopies j (c, false)) := ⟨a - D.strandCopies j (c, true), by omega⟩
        exact hQ ⟨c, .inl ⟨a₀, by simp [a₀]; omega⟩⟩
          (next _ (Setoid.symm' _ (rel_southPort_northPort a₀ a (by simp [a₀]; omega))))
      let r : Fin (D.strandCopies j (c, true)) :=
        ⟨D.strandCopies j (c, true) - a - 1, by omega⟩
      exact ⟨westPort r, fst_westPort r,
        next _ (rel_northPort_westPort a r (by simp [r]; omega))⟩
    · obtain ⟨r, rfl⟩ := exists_westPort_eq hp
      have hr : D.strandCopies j (c, true) ≤ r + D.strandCopies j (c, false) := by
        by_contra hlt
        let r' : Fin (D.strandCopies j (c, true)) := ⟨D.strandCopies j (c, false) + r, by omega⟩
        refine hQ ⟨c, .inr ⟨r, by omega⟩⟩ (next _ ?_)
        exact rel_westPort_eastPort r r' (show (r : ℕ) + D.strandCopies j (c, false) =
          D.strandCopies j (c, false) + r by omega)
      let a : Fin (D.strandCopies j (c, false)) :=
        ⟨D.strandCopies j (c, true) - r - 1, by omega⟩
      exact ⟨northPort a, fst_northPort a,
        next _ (Setoid.symm' _ (rel_northPort_westPort a r (by simp [a]; omega)))⟩
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rw [D.inVisit_edge]
    · refine ⟨turn x, fun hy => ?_⟩
      have := turn _ hy
      rwa [D.smoothPartner_involutive ∅ x] at this
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i k => exact i.trans k

/-- The loops of the all-`A` state of a cable: at most `|a - b|` for each crossing, and for each
all-`A` circle of the diagram the parallels over a chosen one of its slots. -/
theorem card_modelSetoid_empty_le (ρ : Quotient (D.stateSetoid ∅) → Fin D.numCrossings × Fin 4)
    (hρ : ∀ q, Quotient.mk'' (ρ q) = q) :
    Nat.card (Quotient (modelSetoid D j ∅)) ≤
      (∑ c, ((D.strandCopies j (c, false) - D.strandCopies j (c, true)) +
        (D.strandCopies j (c, true) - D.strandCopies j (c, false)))) +
      ∑ᶠ q, j (D.componentOf (ρ q)) := by
  classical
  have : Fintype (Quotient (D.stateSetoid ∅)) := Fintype.ofFinite _
  have hcopy : ∀ q, j (D.componentOf (ρ q)) = D.strandCopies j (D.inVisit (ρ q)) := fun q =>
    congrArg j (D.componentAt_inVisit _).symm
  let f : ThroughIndex D j ⊕ (Σ q, Fin (j (D.componentOf (ρ q)))) → Quotient (modelSetoid D j ∅) :=
    Sum.elim (fun t => Quotient.mk'' (.inl (throughPort t, false)))
      fun u => Quotient.mk'' (.inl (⟨D.inVisit (ρ u.1), Fin.cast (hcopy u.1) u.2⟩, false))
  have hf : Function.Surjective f := by
    intro Q
    by_cases hQ : ∀ t, Quotient.mk'' (Sum.inl (throughPort t, false)) ≠ Q
    · induction Q using Quotient.inductionOn' with | _ z => ?_
      obtain ⟨p, hp⟩ := exists_rel_port z
      let x : Fin D.numCrossings × Fin 4 := (p.1.1, D.inSlot p.1.1 p.1.2)
      obtain ⟨q, hq1, hq2⟩ := (meets_iff_of_stateSetoid hQ
        (Quotient.exact' (hρ (Quotient.mk'' x))).symm).1
          ⟨p, (D.inVisit_inSlot p.1).symm, Quotient.sound' hp⟩
      obtain ⟨v, k⟩ := q
      obtain rfl : v = D.inVisit (ρ (Quotient.mk'' x)) := hq1
      exact ⟨.inr ⟨Quotient.mk'' x, Fin.cast (hcopy _).symm k⟩, hq2⟩
    · obtain ⟨t, ht⟩ := not_forall_not.1 hQ
      exact ⟨.inl t, ht⟩
  refine (Nat.card_le_card_of_surjective f hf).trans (le_of_eq ?_)
  rw [finsum_eq_sum_of_fintype]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- With at most `N` parallels of each component, the all-`A` circles of a cable are at most
`∑ |a - b|` and `N` for each all-`A` circle of the diagram, with `d` to spare if some component
has at most `N - d`. -/
theorem stateCircles_cable_empty_add_le {N : ℕ} (hj : ∀ i, j i ≤ N) {i : D.Component}
    {d : ℕ} (hd : j i + d ≤ N) :
    (D.cable j).stateCircles ∅ + d ≤
      (∑ c, ((D.strandCopies j (c, false) - D.strandCopies j (c, true)) +
        (D.strandCopies j (c, true) - D.strandCopies j (c, false)))) +
      N * D.stateCircles ∅ := by
  classical
  have : Fintype (Quotient (D.stateSetoid ∅)) := Fintype.ofFinite _
  -- the slot over which fewest parallels run is chosen on each circle
  let ρ : Quotient (D.stateSetoid ∅) → Fin D.numCrossings × Fin 4 := fun q =>
    if h : ∃ x, Quotient.mk'' x = q ∧ D.componentOf x = i then h.choose else q.out
  have hρ : ∀ q, Quotient.mk'' (ρ q) = q := fun q => by
    simp only [ρ]
    split_ifs with h
    · exact h.choose_spec.1
    · exact q.out_eq
  have hfree := freeParallels_eq_sum D j
  have h := card_modelSetoid_empty_le (j := j) ρ hρ
  rw [← loops_eq_card_modelSetoid, finsum_eq_sum_of_fintype] at h
  rw [← loops_modelPairing D j ∅, UnorientedDiagram.stateCircles_eq,
    Nat.card_eq_fintype_card, mul_add, hfree]
  have hq : ∀ q ∈ (univ : Finset (Quotient (D.stateSetoid ∅))), j (D.componentOf (ρ q)) ≤ N :=
    fun q _ => hj _
  have hk : ∀ k ∈ (univ : Finset (Fin D.numFreeCircles)), j (Sum.inr k) ≤ N := fun k _ => hj _
  have s₁ := Finset.sum_le_card_nsmul _ _ _ hq
  have s₂ := Finset.sum_le_card_nsmul _ _ _ hk
  simp only [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm _ N] at s₁ s₂
  suffices (∑ q, j (D.componentOf (ρ q))) + (∑ k, j (Sum.inr k)) + d ≤
      N * Fintype.card (Quotient (D.stateSetoid ∅)) + N * D.numFreeCircles by omega
  obtain ⟨S, hS⟩ | k := i
  · obtain ⟨x, -, hx⟩ := mem_image.1 hS
    have hex : ∃ y, Quotient.mk'' (s₁ := D.stateSetoid ∅) y = Quotient.mk'' x ∧
        D.componentOf y = Sum.inl ⟨S, hS⟩ :=
      ⟨x, rfl, congrArg Sum.inl (Subtype.ext hx)⟩
    have : (∑ q, j (D.componentOf (ρ q))) + d ≤
        N * Fintype.card (Quotient (D.stateSetoid ∅)) := by
      refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_card_nsmul univ
        (fun q => j (D.componentOf (ρ q)) + if q = Quotient.mk'' x then d else 0) N fun q _ => ?_)
        (by rw [card_univ, smul_eq_mul, mul_comm]))
      · rw [sum_add_distrib, sum_ite_eq' univ, if_pos (mem_univ _)]
      · split_ifs with hq'
        · subst hq'
          simp only [ρ]
          rw [dif_pos hex, hex.choose_spec.2]
          exact hd
        · simpa using hj _
    omega
  · have : (∑ k', j (Sum.inr k')) + d ≤ N * D.numFreeCircles := by
      refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_card_nsmul univ
        (fun k' => j (Sum.inr k') + if k' = k then d else 0) N fun k' _ => ?_)
        (by rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]))
      · rw [sum_add_distrib, sum_ite_eq' univ, if_pos (mem_univ _)]
      · split_ifs with hk'
        · subst hk'; exact hd
        · simpa using hj _
    omega

/-- A crossing of `a` parallels with `b`, counted twice over for each straight passage, weighs no
more than one of `N` with `N`. -/
theorem mul_add_two_mul_dist_le {a b N : ℕ} (hN : 2 ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    a * b + 2 * ((a - b) + (b - a)) ≤ N * N := by
  have key : ∀ a b : ℕ, b ≤ a → a ≤ N → a * b + 2 * (a - b) ≤ N * N := fun a b hba ha => by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hba
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Nat.add_sub_cancel_left]
    nlinarith
  rcases le_total b a with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    exact key a b h ha
  · rw [Nat.sub_eq_zero_of_le h, zero_add, mul_comm a b]
    exact key b a h hb

/-- Among the cables with at most `N ≥ 2` parallels of each component, only that with `N` of each
reaches the exponent `N² c + 2 N s_A`. -/
theorem cable_exponent_lt {N : ℕ} (hN : 2 ≤ N) (hj : ∀ i, j i ≤ N) {i : D.Component}
    (hi : j i < N) :
    (D.cable j).numCrossings + 2 * (D.cable j).stateCircles ∅ <
      N ^ 2 * D.numCrossings + 2 * N * D.stateCircles ∅ := by
  have h := stateCircles_cable_empty_add_le hj (i := i) (d := 1) hi
  have hc : (D.cable j).numCrossings =
      ∑ c, D.strandCopies j (c, false) * D.strandCopies j (c, true) := rfl
  have hsum : ∑ c, (D.strandCopies j (c, false) * D.strandCopies j (c, true) +
      2 * ((D.strandCopies j (c, false) - D.strandCopies j (c, true)) +
        (D.strandCopies j (c, true) - D.strandCopies j (c, false)))) ≤ N * N * D.numCrossings := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (N * N) fun c _ =>
      mul_add_two_mul_dist_le hN (hj _) (hj _)) ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [sum_add_distrib, ← mul_sum] at hsum
  calc (D.cable j).numCrossings + 2 * (D.cable j).stateCircles ∅
      < (D.cable j).numCrossings + 2 * ((D.cable j).stateCircles ∅ + 1) := by omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _
    _ ≤ _ := by rw [hc, sq]; nlinarith [hsum]

end Canon.LinkDiagram

end
