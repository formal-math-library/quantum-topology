import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.BlockCorner
import Canon.Other.Proofs.Lemmas.Knot.Erasure

/-!
# Components and erasures of grid cables

The parallels of a grid cable run straight through the grids, so a grid cable has `m` times the
components of its diagram, erasing whole grids gives the grid cable of the erased diagram, and a
diagram has only one grid cable up to isomorphism.
-/

namespace Canon.UnorientedDiagram

variable {D D' E E' : UnorientedDiagram} {m n : ℕ} [NeZero m]

/-- The side of the grid at which the line through a slot of it ends, on the slot's own side, and
the number of the line there. -/
def lineLabel (u : (Fin n × Fin m × Fin m) × Fin 4) : (Fin n × Fin 4) × Fin m :=
  ((u.1.1, u.2), ![u.1.2.1, u.1.2.2, u.1.2.1.rev, u.1.2.2.rev] u.2)

theorem lineLabel_gridPort (x : Fin n × Fin 4) (p : Fin m) : lineLabel (gridPort x p) = (x, p) := by
  obtain ⟨c, r⟩ := x
  match r with
  | 0 | 1 | 2 | 3 => simp [lineLabel, gridPort]

omit [NeZero m] in
theorem lineLabel_add_two (u : (Fin n × Fin m × Fin m) × Fin 4) :
    lineLabel (u.1, u.2 + 2) = (((lineLabel u).1.1, (lineLabel u).1.2 + 2),
      (lineLabel u).2.rev) := by
  obtain ⟨c, r⟩ := u
  match r with
  | 0 | 1 | 2 | 3 => simp [lineLabel]

/-- A slot of a grid is at the port of its line or is joined to a neighbour inside the grid. -/
theorem gridSlot_cases (u : (Fin n × Fin m × Fin m) × Fin 4) :
    (∃ x p, u = gridPort x p) ∨
    (∃ (c : Fin n) (a a' b : Fin m), (a : ℕ) + 1 = a' ∧
      (u = ((c, a, b), 1) ∨ u = ((c, a', b), 3))) ∨
    ∃ (c : Fin n) (a b b' : Fin m), (b : ℕ) + 1 = b' ∧
      (u = ((c, a, b), 2) ∨ u = ((c, a, b'), 0)) := by
  obtain ⟨⟨c, a, b⟩, r⟩ := u
  match r with
  | 0 =>
    by_cases h : (b : ℕ) = 0
    · obtain rfl : b = 0 := Fin.ext (by simp [h])
      exact Or.inl ⟨(c, 0), a, by simp [gridPort]⟩
    · exact Or.inr (Or.inr ⟨c, a, ⟨b - 1, by omega⟩, b, by simp; omega, Or.inr rfl⟩)
  | 1 =>
    by_cases h : (a : ℕ) + 1 < m
    · exact Or.inr (Or.inl ⟨c, a, ⟨a + 1, h⟩, b, rfl, Or.inl rfl⟩)
    · obtain rfl : a = Fin.rev 0 := Fin.ext (by simp [Fin.val_rev]; omega)
      exact Or.inl ⟨(c, 1), b, by simp [gridPort]⟩
  | 2 =>
    by_cases h : (b : ℕ) + 1 < m
    · exact Or.inr (Or.inr ⟨c, a, b, ⟨b + 1, h⟩, rfl, Or.inl rfl⟩)
    · obtain rfl : b = Fin.rev 0 := Fin.ext (by simp [Fin.val_rev]; omega)
      exact Or.inl ⟨(c, 2), a.rev, by simp [gridPort]⟩
  | 3 =>
    by_cases h : (a : ℕ) = 0
    · obtain rfl : a = 0 := Fin.ext (by simp [h])
      exact Or.inl ⟨(c, 3), b.rev, by simp [gridPort]⟩
    · exact Or.inr (Or.inl ⟨c, ⟨a - 1, by omega⟩, a, b, by simp; omega, Or.inr rfl⟩)

variable {φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m}

theorem PortEdges.edge_port (h : PortEdges D φ) (x : Fin D.numCrossings × Fin 4) (p : Fin m) :
    E.edge (Prod.map φ.symm id (gridPort x p)) =
      Prod.map φ.symm id (gridPort (D.edge x) p.rev) :=
  (φ.prodCongr (Equiv.refl (Fin 4))).injective
    ((h x p (Prod.map φ.symm id (gridPort x p)) (by simp [Prod.map])).trans (by simp [Prod.map]))

/-- Along a line of the grid of a crossing that is passed straight through, every slot reaches
the port of its side. -/
theorem GridEdges.rel_port (h : GridEdges φ) (c : Fin D.numCrossings)
    {g : Fin E.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4}
    (hg : ∀ a b r, g (φ.symm (c, a, b), r) = (φ.symm (c, a, b), r + 2)) (a b : Fin m) (r : Fin 4) :
    generatedSetoid E.edge g (φ.symm (c, a, b), r)
      (Prod.map φ.symm id (gridPort (lineLabel ((c, a, b), r)).1 (lineLabel ((c, a, b), r)).2)) := by
  set R := generatedSetoid E.edge g
  have hop : ∀ a b r, R (φ.symm (c, a, b), r) (φ.symm (c, a, b), r + 2) := fun a b r =>
    .rel _ _ (Or.inr (hg a b r))
  have col : ∀ (k : ℕ) (a b : Fin m), (b : ℕ) = k →
      R (φ.symm (c, a, b), 0) (φ.symm (c, a, 0), 0) := by
    intro k
    induction k with
    | zero => intro a b hb; rw [Fin.ext (a := b) (b := 0) (by simp [hb])]
    | succ k ih =>
      intro a b hb
      refine R.trans' ?_ (R.trans' (hop a ⟨k, by omega⟩ 2) (ih a ⟨k, by omega⟩ rfl))
      exact .rel _ _ (Or.inl (h.edge_zero (by simp [hb])))
  have row : ∀ (k : ℕ) (a b : Fin m), (a : ℕ) = k →
      R (φ.symm (c, a, b), 3) (φ.symm (c, 0, b), 3) := by
    intro k
    induction k with
    | zero => intro a b ha; rw [Fin.ext (a := a) (b := 0) (by simp [ha])]
    | succ k ih =>
      intro a b ha
      refine R.trans' ?_ (R.trans' (hop ⟨k, by omega⟩ b 1) (ih ⟨k, by omega⟩ b rfl))
      exact .rel _ _ (Or.inl (h.edge_three (by simp [ha])))
  match r with
  | 0 => simpa [lineLabel, gridPort] using col b a b rfl
  | 1 =>
    have := R.trans' (R.trans' (hop a b 1) (row a a b rfl))
      (R.trans' (R.symm' (row _ (Fin.rev 0) b rfl)) (hop (Fin.rev 0) b 3))
    simpa [lineLabel, gridPort] using this
  | 2 =>
    have := R.trans' (R.trans' (hop a b 2) (col b a b rfl))
      (R.trans' (R.symm' (col _ a (Fin.rev 0) rfl)) (hop a (Fin.rev 0) 0))
    simpa [lineLabel, gridPort] using this
  | 3 => simpa [lineLabel, gridPort] using row a a b rfl

/-- Passing straight through a grid joins the opposite ports of a line. -/
theorem GridEdges.rel_port_opposite (h : GridEdges φ) (x : Fin D.numCrossings × Fin 4)
    {g : Fin E.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4}
    (hg : ∀ a b r, g (φ.symm (x.1, a, b), r) = (φ.symm (x.1, a, b), r + 2)) (p : Fin m) :
    generatedSetoid E.edge g (Prod.map φ.symm id (gridPort x p))
      (Prod.map φ.symm id (gridPort (D.opposite x) p.rev)) := by
  obtain ⟨a, b, hu⟩ : ∃ a b, gridPort x p = ((x.1, a, b), x.2) := ⟨_, _, rfl⟩
  have h2 := h.rel_port x.1 hg a b (x.2 + 2)
  rw [lineLabel_add_two ((x.1, a, b), x.2), ← hu, lineLabel_gridPort] at h2
  refine .trans _ _ _ (.rel _ _ (Or.inr ?_)) h2
  rw [hu]
  exact hg a b x.2

/-- The circles of straight passage in a grid cable are `m` times those of its diagram. -/
theorem card_quotient_gridCable (hport : PortEdges D φ) (hgrid : GridEdges φ) :
    Nat.card (Quotient (generatedSetoid E.edge E.opposite)) =
      m * Nat.card (Quotient (generatedSetoid D.edge D.opposite)) := by
  rw [← card_quotient_parallels D.edge_edge D.edge_ne D.opposite_involutive D.opposite_ne]
  have hg : ∀ c a b r, E.opposite (φ.symm (c, a, b), r) = (φ.symm (c, a, b), r + 2) :=
    fun _ _ _ _ => rfl
  refine card_quotient_eq_of_inverse (fun y => lineLabel (Prod.map φ id y))
    (fun u => Prod.map φ.symm id (gridPort u.1 u.2)) (fun y z hyz => ?_)
    (Setoid.eqvGen_le ?_) (fun y => ?_) fun u => ?_
  · refine generatedSetoid_map (fun y => lineLabel (Prod.map φ id y)) (fun y => ?_) (fun y => ?_) hyz
    · rcases gridSlot_cases (Prod.map φ id y) with ⟨x, p, hy⟩ | ⟨c, a, a', b, ha, hy | hy⟩ |
        ⟨c, a, b, b', hb, hy | hy⟩
      · rw [hport x p y hy, hy, lineLabel_gridPort, lineLabel_gridPort]
        exact .rel _ _ (Or.inl rfl)
      all_goals
        obtain rfl : y = Prod.map φ.symm id _ :=
          (φ.prodCongr (Equiv.refl (Fin 4))).injective (hy.trans (by simp [Prod.map]; rfl))
        refine .rel _ _ (Or.inr ?_)
        simp only [Prod.map, id]
        first
          | rw [hgrid.edge_one ha]
          | rw [hgrid.edge_three ha]
          | rw [hgrid.edge_two hb]
          | rw [hgrid.edge_zero hb]
        simp [lineLabel, opposite]
    · refine .rel _ _ (Or.inr ?_)
      obtain ⟨c, r⟩ := y
      exact (lineLabel_add_two (φ c, r)).symm
  · rintro u v (rfl | rfl)
    · exact .rel _ _ (Or.inl (hport.edge_port u.1 u.2))
    · exact hgrid.rel_port_opposite u.1 (hg u.1.1) u.2
  · obtain ⟨c, r⟩ := y
    have := hgrid.rel_port (φ c).1 (hg (φ c).1) (φ c).2.1 (φ c).2.2 r
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
    exact .symm _ _ this
  · simp [Prod.map, lineLabel_gridPort]

/-- A grid cable has `m` times the components of its diagram. -/
theorem numComponents_gridCable (hfree : E.numFreeCircles = m * D.numFreeCircles)
    (hport : PortEdges D φ) (hgrid : GridEdges φ) :
    E.numComponents = m * D.numComponents := by
  rw [numComponents_eq_card_quotient, numComponents_eq_card_quotient, hfree,
    card_quotient_gridCable hport hgrid, mul_add]

/-- Erasing whole grids of a grid cable gives a grid cable of the erased diagram. -/
theorem isGridCable_of_isErasure (hfree : E.numFreeCircles = m * D.numFreeCircles)
    (hport : PortEdges D φ) (hgrid : GridEdges φ) {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (he : D.IsErasure S D' e)
    {U : Finset (Fin E.numCrossings)} (hU : ∀ c, c ∈ U ↔ (φ c).1 ∈ S)
    {e' : Fin E'.numCrossings → Fin E.numCrossings} (he' : E.IsErasure U E' e')
    {χ : Fin D.numCrossings × Fin 4 → Bool}
    (hχ : ∀ x, χ (D.edge x) = !χ x ∧ χ (D.opposite x) = !χ x)
    (hχ' : ∀ x, χ (Prod.map e id (D'.edge x)) = !χ (Prod.map e id x)) :
    IsGridCable D' E' m := by
  classical
  have hmem : ∀ u : Fin D'.numCrossings × Fin m × Fin m,
      φ.symm (e u.1, u.2) ∈ Set.range e' := fun u =>
    (he'.mem_range _).2 (by simp [hU, he.apply_not_mem])
  choose ψ hψ using hmem
  have hψb : Function.Bijective ψ := by
    refine ⟨fun u v huv => ?_, fun i => ?_⟩
    · have := φ.symm.injective ((hψ u).symm.trans ((congrArg e' huv).trans (hψ v)))
      exact Prod.ext (he.injective (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
    · obtain ⟨c, hc⟩ := (he.mem_range (φ (e' i)).1).2 fun h => he'.apply_not_mem i ((hU _).2 h)
      exact ⟨(c, (φ (e' i)).2), he'.injective ((hψ _).trans (by simp [hc]))⟩
  let φ' := (Equiv.ofBijective ψ hψb).symm
  have hmap : ∀ u : (Fin D'.numCrossings × Fin m × Fin m) × Fin 4,
      Prod.map e' id (φ'.symm u.1, u.2) = (φ.symm (e u.1.1, u.1.2), u.2) := fun u =>
    Prod.ext (hψ u.1) rfl
  have hlev : ∀ x y, D.throughSetoid S x y → ∀ p : Fin m,
      E.throughSetoid U (Prod.map φ.symm id (gridPort x (if χ x then p else p.rev)))
        (Prod.map φ.symm id (gridPort y (if χ y then p else p.rev))) := by
    intro x y hxy p
    refine generatedSetoid_map
      (fun x => Prod.map φ.symm id (gridPort x (if χ x then p else p.rev)))
      (fun x => .rel _ _ (Or.inl ?_)) (fun x => ?_) hxy
    · rw [hport.edge_port, (hχ x).1]
      cases χ x <;> simp
    · by_cases hx : x.1 ∈ S
      · rw [passThrough, if_pos hx, (hχ x).2]
        have := hgrid.rel_port_opposite x (g := E.passThrough U)
          (fun a b r => by simp [passThrough, hU, hx, opposite]) (if χ x then p else p.rev)
        cases hb : χ x <;> simpa [hb] using this
      · rw [passThrough, if_neg hx]
  have hport' : PortEdges D' φ' := by
    intro x p y hy
    obtain rfl : y = Prod.map φ'.symm id (gridPort x p) :=
      (φ'.prodCongr (Equiv.refl (Fin 4))).injective (hy.trans (by simp [Prod.map]))
    refine (congrArg _ (he'.edge_eq
      (y := Prod.map φ'.symm id (gridPort (D'.edge x) p.rev)) (fun hh => ?_) ?_)).trans
      (by simp [Prod.map])
    · have := (φ'.symm.injective.prodMap Function.injective_id) hh
      have h2 := congrArg (fun u => (lineLabel u).1) this
      simp only [lineLabel_gridPort] at h2
      exact D'.edge_ne x h2
    · have key := hlev _ _ (he.rel x) (if χ (Prod.map e id x) then p else p.rev)
      rw [hχ'] at key
      have hx : ∀ (z : Fin D'.numCrossings × Fin 4) (q : Fin m),
          Prod.map φ.symm id (gridPort (Prod.map e id z) q) =
            Prod.map e' id (Prod.map φ'.symm id (gridPort z q)) := fun z q =>
        (hmap (gridPort z q)).symm
      rw [hx, hx] at key
      cases hb : χ (Prod.map e id x) <;> simpa [hb] using key
  have hgrid' : GridEdges φ' := by
    refine ⟨fun c a b a' ha y hy => ?_, fun c a b b' hb y hy => ?_⟩
    all_goals
      obtain rfl : y = Prod.map φ'.symm id _ :=
        (φ'.prodCongr (Equiv.refl (Fin 4))).injective (hy.trans (by simp [Prod.map]; rfl))
    · refine (congrArg _ (he'.edge_eq_of_edge (y := (φ'.symm (c, a', b), 3)) ?_)).trans
        (by simp [Prod.map])
      exact (congrArg _ (hmap ((c, a, b), 1))).trans
        ((hgrid.edge_one ha).trans (hmap ((c, a', b), 3)).symm)
    · refine (congrArg _ (he'.edge_eq_of_edge (y := (φ'.symm (c, a, b'), 0)) ?_)).trans
        (by simp [Prod.map])
      exact (congrArg _ (hmap ((c, a, b), 2))).trans
        ((hgrid.edge_two hb).trans (hmap ((c, a, b'), 0)).symm)
  refine ⟨?_, φ', hport', hgrid'⟩
  have h1 := he'.numComponents_eq
  rw [numComponents_gridCable hfree hport hgrid, ← he.numComponents_eq,
    numComponents_eq_card_quotient, numComponents_eq_card_quotient,
    card_quotient_gridCable hport' hgrid', mul_add] at h1
  omega

/-- A diagram has one grid cable up to isomorphism. -/
theorem IsGridCable.isIso (h : IsGridCable D E m) (h' : IsGridCable D E' m) : E.IsIso E' := by
  obtain ⟨hf, φ, hport, hgrid⟩ := (isGridCable_iff D E).1 h
  obtain ⟨hf', φ', hport', hgrid'⟩ := (isGridCable_iff D E').1 h'
  refine ⟨hf.trans hf'.symm, φ.trans φ'.symm, fun _ => false, fun y => ?_⟩
  simp only [Bool.false_eq_true, if_false, add_zero]
  obtain ⟨u, rfl⟩ : ∃ u, y = Prod.map φ.symm id u := ⟨Prod.map φ id y, by simp [Prod.map]⟩
  rcases gridSlot_cases u with ⟨x, p, rfl⟩ | ⟨c, a, a', b, ha, rfl | rfl⟩ |
    ⟨c, a, b, b', hb, rfl | rfl⟩
  · rw [hport.edge_port]
    simpa [Prod.map] using (hport'.edge_port x p).symm
  all_goals
    simp only [Prod.map, id]
    first
      | rw [hgrid.edge_one ha]
      | rw [hgrid.edge_three ha]
      | rw [hgrid.edge_two hb]
      | rw [hgrid.edge_zero hb]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    first
      | rw [hgrid'.edge_one ha]
      | rw [hgrid'.edge_three ha]
      | rw [hgrid'.edge_two hb]
      | rw [hgrid'.edge_zero hb]

end Canon.UnorientedDiagram
