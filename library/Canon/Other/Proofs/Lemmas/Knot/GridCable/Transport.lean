import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.BlockCorner

/-!
# Grid cables of isomorphic diagrams

A grid cable of a diagram, with the slots turned in the grids of the crossings that an isomorphism
turns, is a grid cable of the isomorphic diagram.

## Main results

* `Canon.UnorientedDiagram.IsGridCable.exists_of_isIso`
-/

namespace Canon.UnorientedDiagram

variable {m : ℕ} [NeZero m] {D D' E : UnorientedDiagram}

/-- A port seen from the opposite slot. -/
theorem gridPort_add_two {n : ℕ} (x : Fin n × Fin 4) (p : Fin m) :
    gridPort (x.1, x.2 + 2) p =
      ((x.1, (gridPort x p).1.2.1.rev, (gridPort x p).1.2.2.rev), x.2 + 2) := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [gridPort]

/-- A grid cable of a diagram gives one of each isomorphic diagram, up to isomorphism. -/
theorem IsGridCable.exists_of_isIso (h : IsGridCable D E m) (hiso : D.IsIso D') :
    ∃ E', E.IsIso E' ∧ IsGridCable D' E' m := by
  obtain ⟨hfree, φ, hport, hgrid⟩ := (isGridCable_iff D E).1 h
  obtain ⟨hf, e, r, he⟩ := hiso
  let k : Fin E.numCrossings → Fin 4 := fun y => if r (φ y).1 then 2 else 0
  have h22 : ∀ a : Fin 4, (a = 0 ∨ a = 2) → ∀ s, s + a + a = s ∧ s - a = s + a := by decide
  have hk : ∀ y s, s + k y + k y = s ∧ s - k y = s + k y := fun y => h22 (k y) (by
    by_cases hr : r (φ y).1 <;> simp [k, hr])
  let turn : Fin D.numCrossings → Fin m × Fin m → Fin m × Fin m := fun c z =>
    if r c then (z.1.rev, z.2.rev) else z
  have hturn : ∀ c z, turn c (turn c z) = z := fun c z => by
    by_cases hr : r c <;> simp [turn, hr]
  let φ' : Fin E.numCrossings ≃ Fin D'.numCrossings × Fin m × Fin m :=
    φ.trans
      { toFun := fun u => (e u.1, turn u.1 u.2)
        invFun := fun u => (e.symm u.1, turn (e.symm u.1) u.2)
        left_inv := fun u => by simp [hturn]
        right_inv := fun u => by simp [hturn] }
  let T : (Fin D.numCrossings × Fin m × Fin m) × Fin 4 →
      (Fin D'.numCrossings × Fin m × Fin m) × Fin 4 :=
    fun u => ((e u.1.1, turn u.1.1 u.1.2), u.2 + if r u.1.1 then 2 else 0)
  let ρ : Fin E.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4 :=
    fun y => (y.1, y.2 + k y.1)
  have hρ : ∀ y, ρ (ρ y) = y := fun y => Prod.ext rfl (hk y.1 y.2).1
  have hedge : ∀ y : Fin E.numCrossings × Fin 4, (E.rotate k).edge y = ρ (E.edge (ρ y)) :=
    fun y => Prod.ext rfl (hk _ _).2
  have hmap : ∀ y, Prod.map φ' id (ρ y) = T (Prod.map φ id y) := fun y => rfl
  have hTport : ∀ (x : Fin D.numCrossings × Fin 4) (p : Fin m),
      T (gridPort x p) = gridPort (e x.1, x.2 + if r x.1 then 2 else 0) p := fun x p => by
    obtain ⟨c, s⟩ := x
    simp only [T, turn, gridPort]
    by_cases hr : r c
    · simp only [hr, if_true]
      exact (gridPort_add_two (e c, s) p).symm
    · simp [hr]
  have hT : ∀ y u, Prod.map φ' id y = T u → Prod.map φ id (ρ y) = u := fun y u hy => by
    obtain ⟨z, rfl⟩ : ∃ z, Prod.map φ id z = u := ⟨Prod.map φ.symm id u, by simp [Prod.map]⟩
    rw [← hmap] at hy
    rw [(φ'.injective.prodMap Function.injective_id) hy, hρ]
  have hstep : ∀ y u v, Prod.map φ' id y = T u →
      Prod.map φ id (E.edge (ρ y)) = v → Prod.map φ' id ((E.rotate k).edge y) = T v := by
    intro y u v _ hv
    rw [hedge, hmap, hv]
  refine ⟨E.rotate k, ⟨rfl, Equiv.refl _, fun y => r (φ y).1, fun y => ?_⟩,
    (isGridCable_iff D' _).2 ⟨hfree.trans (congrArg _ hf), φ', ?_, ?_⟩⟩
  · show ρ (E.edge y) = (E.rotate k).edge (ρ y)
    rw [hedge, hρ]
  · intro x' p y hy
    obtain ⟨x, rfl⟩ : ∃ x : Fin D.numCrossings × Fin 4,
        (e x.1, x.2 + if r x.1 then 2 else 0) = x' :=
      ⟨(e.symm x'.1, x'.2 - if r (e.symm x'.1) then 2 else 0), by simp⟩
    rw [← hTport] at hy
    exact (hstep y _ _ hy (hport x p _ (hT _ _ hy))).trans
      ((hTport _ _).trans (congrArg (gridPort · p.rev) (he x)))
  · have h13 : ∀ s : Fin 4, s + 2 + 2 = s := by decide
    refine ⟨fun c a b a' ha y hy => ?_, fun c a b b' hb y hy => ?_⟩
    all_goals
      obtain ⟨c, rfl⟩ := e.surjective c
      by_cases hr : r c
    · have hy' : Prod.map φ' id y = T ((c, a.rev, b.rev), 3) := hy.trans (by simp [T, turn, hr])
      refine (hstep y _ ((c, a'.rev, b.rev), 1) hy' ?_).trans (by simp [T, turn, hr])
      rw [show ρ y = (φ.symm (c, a.rev, b.rev), 3) from
        (φ.injective.prodMap Function.injective_id) ((hT _ _ hy').trans (by simp))]
      rw [hgrid.edge_three (a := a'.rev) (by simp only [Fin.val_rev]; omega)]
      simp
    · have hy' : Prod.map φ' id y = T ((c, a, b), 1) := hy.trans (by simp [T, turn, hr])
      refine (hstep y _ ((c, a', b), 3) hy' ?_).trans (by simp [T, turn, hr])
      exact hgrid.1 c a b a' ha _ (hT _ _ hy')
    · have hy' : Prod.map φ' id y = T ((c, a.rev, b.rev), 0) := hy.trans (by simp [T, turn, hr])
      refine (hstep y _ ((c, a.rev, b'.rev), 2) hy' ?_).trans (by simp [T, turn, hr])
      rw [show ρ y = (φ.symm (c, a.rev, b.rev), 0) from
        (φ.injective.prodMap Function.injective_id) ((hT _ _ hy').trans (by simp))]
      rw [hgrid.edge_zero (b := b'.rev) (by simp only [Fin.val_rev]; omega)]
      simp
    · have hy' : Prod.map φ' id y = T ((c, a, b), 2) := hy.trans (by simp [T, turn, hr])
      refine (hstep y _ ((c, a, b'), 0) hy' ?_).trans (by simp [T, turn, hr])
      exact hgrid.2 c a b b' hb _ (hT _ _ hy')

end Canon.UnorientedDiagram
