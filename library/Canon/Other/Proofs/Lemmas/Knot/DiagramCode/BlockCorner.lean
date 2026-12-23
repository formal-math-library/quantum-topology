import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic

/-!
# Corners of blocks of crossings

Two bundles of parallels cross in a grid of crossings. Seen from a face at the grid, the grid lies
between two of the sides of its crossings; `IsCorner` records this view, with the parallels of
both bundles numbered from the face, and `CornersJoin` records that the parallels leading on from
one corner are those leading back from the next. The grids of a grid cable are corners in every
view.
-/

namespace Canon.UnorientedDiagram

variable {D E : UnorientedDiagram} {p q r : ℕ}

/-- `K i o` is where parallel `i`, which leads back along the face through the slots `f`, crosses
parallel `o`, which leads on through the slots `f + 1`; both are numbered from the face. -/
structure IsCorner (D : UnorientedDiagram) (K : Fin p → Fin q → Fin D.numCrossings) (f : Fin 4) :
    Prop where
  /-- The crossings of the corner are different. -/
  injective : ∀ (i i' : Fin p) (o o' : Fin q), K i o = K i' o' → i = i' ∧ o = o'
  /-- Along a parallel that leads back, the crossed parallels get nearer to the face. -/
  back : ∀ (i : Fin p) (o o' : Fin q), (o : ℕ) + 1 = o' → D.edge (K i o', f) = (K i o, f + 2)
  /-- Along a parallel that leads on, the crossed parallels get nearer to the face. -/
  forth : ∀ (i i' : Fin p) (o : Fin q), (i : ℕ) + 1 = i' → D.edge (K i' o, f + 1) = (K i o, f + 3)

/-- The parallels that lead on from the corner `K` reach the corner `K'` as those leading back
there, with the same numbers. -/
def CornersJoin (D : UnorientedDiagram) (K : Fin p → Fin q → Fin D.numCrossings) (f : Fin 4)
    (K' : Fin q → Fin r → Fin D.numCrossings) (f' : Fin 4) : Prop :=
  ∀ (i : Fin p) (o : Fin q) (i' : Fin r), (i : ℕ) = 0 → (i' : ℕ) = 0 →
    D.edge (K i o, f + 1) = (K' o i', f')

/-- The grid point where, in the view from the sides `f` and `f + 1`, parallel `i` leading back
crosses parallel `o` leading on. -/
def gridCornerPoint {m : ℕ} (f : Fin 4) (i o : Fin m) : Fin m × Fin m :=
  ![(i.rev, o), (o.rev, i.rev), (i, o.rev), (o, i)] f

theorem gridCornerPoint_injective {m : ℕ} (f : Fin 4) {i i' o o' : Fin m}
    (h : gridCornerPoint f i o = gridCornerPoint f i' o') : i = i' ∧ o = o' := by
  match f with
  | 0 | 1 | 2 | 3 => simp_all [gridCornerPoint]

theorem gridCornerPoint_surjective {m : ℕ} (f : Fin 4) (a b : Fin m) :
    ∃ i o, gridCornerPoint f i o = (a, b) := by
  match f with
  | 0 => exact ⟨a.rev, b, by simp [gridCornerPoint]⟩
  | 1 => exact ⟨b.rev, a.rev, by simp [gridCornerPoint]⟩
  | 2 => exact ⟨a, b.rev, by simp [gridCornerPoint]⟩
  | 3 => exact ⟨b, a, by simp [gridCornerPoint]⟩

variable {m : ℕ} [NeZero m] {n : ℕ}

/-- The ports of the side `f` in the view from `f` and `f + 1`. -/
theorem gridPort_eq_back (c : Fin n) (f : Fin 4) (i : Fin m) :
    gridPort (c, f) i.rev = ((c, gridCornerPoint f i 0), f) := by
  match f with
  | 0 | 1 | 2 | 3 => simp [gridPort, gridCornerPoint]

/-- The ports of the side `f + 1` in the view from `f` and `f + 1`. -/
theorem gridPort_eq_forth (c : Fin n) (f : Fin 4) (o : Fin m) :
    gridPort (c, f + 1) o = ((c, gridCornerPoint f 0 o), f + 1) := by
  match f with
  | 0 | 1 | 2 | 3 => simp [gridPort, gridCornerPoint]

/-- The ports of the side `f + 2` in the view from `f` and `f + 1`. -/
theorem gridPort_eq_back_far (c : Fin n) (f : Fin 4) (i : Fin m) :
    gridPort (c, f + 2) i = ((c, gridCornerPoint f i (Fin.rev 0)), f + 2) := by
  match f with
  | 0 | 1 | 2 | 3 => simp [gridPort, gridCornerPoint]

/-- The ports of the side `f + 3` in the view from `f` and `f + 1`. -/
theorem gridPort_eq_forth_far (c : Fin n) (f : Fin 4) (o : Fin m) :
    gridPort (c, f + 3) o.rev = ((c, gridCornerPoint f (Fin.rev 0) o), f + 3) := by
  match f with
  | 0 | 1 | 2 | 3 => simp [gridPort, gridCornerPoint]

section Grid

variable (φ : Fin E.numCrossings ≃ Fin n × Fin m × Fin m)

/-- The edges inside the grids: neighbours in a row and in a column are joined straight. -/
def GridEdges : Prop :=
  (∀ (c : Fin n) (a b a' : Fin m), (a : ℕ) + 1 = a' →
    ∀ y : Fin E.numCrossings × Fin 4, Prod.map φ id y = ((c, a, b), 1) →
    Prod.map φ id (E.edge y) = ((c, a', b), 3)) ∧
  ∀ (c : Fin n) (a b b' : Fin m), (b : ℕ) + 1 = b' →
    ∀ y : Fin E.numCrossings × Fin 4, Prod.map φ id y = ((c, a, b), 2) →
    Prod.map φ id (E.edge y) = ((c, a, b'), 0)

variable {φ}

omit [NeZero m] in
theorem GridEdges.edge_one (h : GridEdges φ) {c : Fin n} {a b a' : Fin m}
    (ha : (a : ℕ) + 1 = a') :
    E.edge (φ.symm (c, a, b), 1) = (φ.symm (c, a', b), 3) :=
  (φ.prodCongr (Equiv.refl (Fin 4))).injective
    ((h.1 c a b a' ha (φ.symm (c, a, b), 1) (by simp)).trans (by simp))

omit [NeZero m] in
theorem GridEdges.edge_two (h : GridEdges φ) {c : Fin n} {a b b' : Fin m}
    (hb : (b : ℕ) + 1 = b') :
    E.edge (φ.symm (c, a, b), 2) = (φ.symm (c, a, b'), 0) :=
  (φ.prodCongr (Equiv.refl (Fin 4))).injective
    ((h.2 c a b b' hb (φ.symm (c, a, b), 2) (by simp)).trans (by simp))

omit [NeZero m] in
theorem GridEdges.edge_three (h : GridEdges φ) {c : Fin n} {a b a' : Fin m}
    (ha : (a : ℕ) + 1 = a') :
    E.edge (φ.symm (c, a', b), 3) = (φ.symm (c, a, b), 1) := by
  rw [← h.edge_one ha, E.edge_edge]

omit [NeZero m] in
theorem GridEdges.edge_zero (h : GridEdges φ) {c : Fin n} {a b b' : Fin m}
    (hb : (b : ℕ) + 1 = b') :
    E.edge (φ.symm (c, a, b'), 0) = (φ.symm (c, a, b), 2) := by
  rw [← h.edge_two hb, E.edge_edge]

omit [NeZero m] in
/-- A grid with straight edges is a corner in every view. -/
theorem GridEdges.isCorner (h : GridEdges φ) (c : Fin n) (f : Fin 4) :
    E.IsCorner (fun i o => φ.symm (c, gridCornerPoint f i o)) f where
  injective i i' o o' hh := gridCornerPoint_injective f
    (congrArg Prod.snd (φ.symm.injective hh) : _)
  back i o o' ho := by
    match f with
    | 0 => simpa [gridCornerPoint] using h.edge_zero ho
    | 1 => simpa [gridCornerPoint] using h.edge_one (a := o'.rev) (a' := o.rev)
              (by simp [Fin.val_rev]; omega)
    | 2 => simpa [gridCornerPoint] using h.edge_two (b := o'.rev) (b' := o.rev)
              (by simp [Fin.val_rev]; omega)
    | 3 => simpa [gridCornerPoint] using h.edge_three ho
  forth i i' o hi := by
    match f with
    | 0 => simpa [gridCornerPoint] using h.edge_one (a := i'.rev) (a' := i.rev)
              (by simp [Fin.val_rev]; omega)
    | 1 => simpa [gridCornerPoint] using h.edge_two (b := i'.rev) (b' := i.rev)
              (by simp [Fin.val_rev]; omega)
    | 2 => simpa [gridCornerPoint] using h.edge_three hi
    | 3 => simpa [gridCornerPoint] using h.edge_zero hi

omit [NeZero m] in
/-- The edges inside a grid are straight as soon as the grid is a corner in some view. -/
theorem gridEdges_of_isCorner
    (h : ∀ c, ∃ f, E.IsCorner (fun i o => φ.symm (c, gridCornerPoint f i o)) f) :
    GridEdges φ := by
  have key : ∀ c (a b a' b' : Fin m), ((a : ℕ) + 1 = a' →
      E.edge (φ.symm (c, a, b), 1) = (φ.symm (c, a', b), 3)) ∧ ((b : ℕ) + 1 = b' →
      E.edge (φ.symm (c, a, b), 2) = (φ.symm (c, a, b'), 0)) := by
    intro c a b a' b'
    obtain ⟨f, hf⟩ := h c
    constructor <;> intro hh
    · match f with
      | 0 => simpa [gridCornerPoint] using hf.forth a'.rev a.rev b (by simp [Fin.val_rev]; omega)
      | 1 => simpa [gridCornerPoint] using hf.back b.rev a'.rev a.rev
              (by simp [Fin.val_rev]; omega)
      | 2 =>
        rw [← E.edge_edge (φ.symm (c, a', b), 3)]
        exact congrArg E.edge (by simpa [gridCornerPoint] using (hf.forth a a' b.rev hh).symm)
      | 3 =>
        rw [← E.edge_edge (φ.symm (c, a', b), 3)]
        exact congrArg E.edge (by simpa [gridCornerPoint] using (hf.back b a a' hh).symm)
    · match f with
      | 0 =>
        rw [← E.edge_edge (φ.symm (c, a, b'), 0)]
        exact congrArg E.edge (by simpa [gridCornerPoint] using (hf.back a.rev b b' hh).symm)
      | 1 => simpa [gridCornerPoint] using hf.forth b'.rev b.rev a.rev
              (by simp [Fin.val_rev]; omega)
      | 2 => simpa [gridCornerPoint] using hf.back a b'.rev b.rev (by simp [Fin.val_rev]; omega)
      | 3 =>
        rw [← E.edge_edge (φ.symm (c, a, b'), 0)]
        exact congrArg E.edge (by simpa [gridCornerPoint] using (hf.forth b b' a hh).symm)
  constructor
  · intro c a b a' ha y hy
    obtain rfl : y = (φ.symm (c, a, b), 1) :=
      (φ.prodCongr (Equiv.refl (Fin 4))).injective (hy.trans (by simp))
    rw [(key c a b a' b).1 ha]; simp
  · intro c a b b' hb y hy
    obtain rfl : y = (φ.symm (c, a, b), 2) :=
      (φ.prodCongr (Equiv.refl (Fin 4))).injective (hy.trans (by simp))
    rw [(key c a b a b').2 hb]; simp

/-- The edges between the grids follow the edges of a diagram, preserving the order round the
grids. -/
def PortEdges (D : UnorientedDiagram)
    (φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m) :
    Prop :=
  ∀ (x : Fin D.numCrossings × Fin 4) (p : Fin m) (y : Fin E.numCrossings × Fin 4),
    Prod.map φ id y = gridPort x p → Prod.map φ id (E.edge y) = gridPort (D.edge x) p.rev

theorem isGridCable_iff (D E : UnorientedDiagram) :
    IsGridCable D E m ↔ E.numFreeCircles = m * D.numFreeCircles ∧
      ∃ φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m,
        PortEdges D φ ∧ GridEdges φ :=
  Iff.rfl

/-- Corners at the two ends of an edge of the diagram are joined. -/
theorem PortEdges.cornersJoin {D : UnorientedDiagram}
    {φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m} (h : PortEdges D φ)
    {c c' : Fin D.numCrossings} {f f' : Fin 4} (he : D.edge (c, f + 1) = (c', f')) :
    E.CornersJoin (fun i o => φ.symm (c, gridCornerPoint f i o)) f
      (fun i o => φ.symm (c', gridCornerPoint f' i o)) f' := by
  intro i o i' hi hi'
  obtain rfl : i = 0 := Fin.ext (by simp [hi])
  obtain rfl : i' = 0 := Fin.ext (by simp [hi'])
  refine (φ.prodCongr (Equiv.refl (Fin 4))).injective ?_
  refine (h (c, f + 1) o _ ?_).trans ?_
  · simp [gridPort_eq_forth]
  · rw [he, gridPort_eq_back]; simp

end Grid

end Canon.UnorientedDiagram
