import Canon.Other.Proofs.Knot.Diagram.Cable
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic

/-!
# The cable with the same number of parallels on every component is a grid cable

The grid point of a crossing of the cable has the lower parallel as column and the upper parallel,
counted upwards when the lower strand points up, as row.
-/

open Finset

namespace Canon.LinkDiagram

variable (D : LinkDiagram) (m : ℕ)

theorem nextCrossed_const (hm : 0 < m) (v : {v // 0 < D.crossedCopies (fun _ => m) v}) :
    (D.nextCrossed (fun _ => m) v).1 = D.nextVisit v.1 := by
  change D.nextVisit^[returnTime D.nextVisit (fun w => 0 < D.crossedCopies (fun _ => m) w) v.1 + 1] v.1 =
    D.nextVisit v.1
  rw [returnTime_eq_zero D.nextVisit (fun w => 0 < D.crossedCopies (fun _ => m) w) v.2 hm]
  rfl

/-- The crossing of the cable at a position of the grid of a crossing. -/
def gridEquiv : Fin (D.cable fun _ => m).numCrossings ≃ Fin D.numCrossings × Fin m × Fin m :=
  (D.cableNumbering fun _ => m).symm.trans ((Equiv.sigmaEquivProd (Fin D.numCrossings) (Fin m × Fin m)).trans
    { toFun := fun u => (u.1, u.2.1, if D.isPositive u.1 then u.2.2.rev else u.2.2)
      invFun := fun u => (u.1, u.2.1, if D.isPositive u.1 then u.2.2.rev else u.2.2)
      left_inv := fun u => by obtain ⟨c, a, b⟩ := u; cases h : D.isPositive c <;> simp [h]
      right_inv := fun u => by obtain ⟨c, a, b⟩ := u; cases h : D.isPositive c <;> simp [h] })

theorem gridEquiv_cableNumbering (c : Fin D.numCrossings) (a b : Fin m) :
    D.gridEquiv m (D.cableNumbering (fun _ => m) ⟨c, a, b⟩) =
      (c, a, if D.isPositive c then b.rev else b) := by
  rw [gridEquiv]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The grid point of the crossing of a visit of the cable. -/
def visitPoint : (Fin D.numCrossings × Bool) → Fin m → Fin m → Fin D.numCrossings × Fin m × Fin m
  | (c, false), k, p => (c, k, p)
  | (c, true), k, p => (c, if D.isPositive c then p else p.rev, if D.isPositive c then k.rev else k)

theorem edge_outSlot_grid (v : Fin D.numCrossings × Bool) (k p : Fin m)
    (y : Fin (D.cable fun _ => m).numCrossings × Fin 4)
    (hy : Prod.map (D.gridEquiv m) id y = (D.visitPoint m v k p, D.outSlot v.1 v.2)) :
    Prod.map (D.gridEquiv m) id ((D.cable fun _ => m).edge y) =
      if h : (p : ℕ) + 1 < m then (D.visitPoint m v k ⟨p + 1, h⟩, D.inSlot v.1 v.2)
      else (D.visitPoint m (D.nextVisit v) k ⟨0, k.pos⟩,
        D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) := by
  have hm : 0 < m := k.pos
  let j : D.Component → ℕ := fun _ => m
  -- a visit of the cable, with the slot by which it leaves and the one by which it enters
  let a : D.CableVisit j := ⟨v, k, p⟩
  let pos : Fin (D.cable j).numCrossings → Bool :=
    fun x => D.isPositive ((D.cableNumbering j).symm x).1
  let E := (D.cableNumbering j).prodCongr (Equiv.refl Bool)
  let slot : D.CableVisit j → Bool → Fin (D.cable j).numCrossings × Fin 4 :=
    fun a o => (slotEquiv pos).symm (E ((D.cableVisitEquiv j).symm a), o)
  have hslot : ∀ (w : Fin D.numCrossings × Bool) (k p : Fin m),
      Prod.map (D.gridEquiv m) id (slot ⟨w, k, p⟩ true) =
        (D.visitPoint m w k p, D.outSlot w.1 w.2) ∧
      Prod.map (D.gridEquiv m) id (slot ⟨w, k, p⟩ false) =
        (D.visitPoint m w k p, D.inSlot w.1 w.2) := by
    rintro ⟨c, b⟩ k p
    cases b <;> cases h : D.isPositive c <;>
      simp [slot, slotEquiv, pos, E, cableVisitEquiv, visitPoint, crossingOrder, h,
        inSlot, outSlot, Prod.map] <;>
      erw [gridEquiv_cableNumbering] <;> simp [h] <;> first | exact Fin.rev_rev _ | rfl
  have hedge : ∀ a, (D.cable j).edge (slot a true) = slot (D.cableSuccessor j a) false := by
    intro a
    change (slotEquiv pos).symm (endSwap _ (slotEquiv pos ((slotEquiv pos).symm _))) = _
    rw [Equiv.apply_symm_apply]
    change (slotEquiv pos).symm (E ((D.cableVisitEquiv j).symm (D.cableSuccessor j
      (D.cableVisitEquiv j (E.symm (E ((D.cableVisitEquiv j).symm a)))))), false) = _
    rw [E.symm_apply_apply, Equiv.apply_symm_apply]
  have hy' : y = slot a true := ((D.gridEquiv m).prodCongr (Equiv.refl (Fin 4))).injective
    ((hy.trans (hslot v k p).1.symm : _))
  have he : (D.cable fun _ => m).edge y = slot (D.cableSuccessor j a) false :=
    hy' ▸ hedge a
  rw [he]
  split_ifs with h
  · rw [show D.cableSuccessor j a = ⟨v, k, ⟨p + 1, h⟩⟩ from dif_pos h]
    exact (hslot v k ⟨p + 1, h⟩).2
  · have hn : D.cableSuccessor j a = ⟨D.nextVisit v, k, ⟨0, k.pos⟩⟩ := by
      refine D.cableVisit_ext j ?_ ?_ ?_
      · exact (congrArg Sigma.fst (dif_neg h)).trans (D.nextCrossed_const m hm ⟨v, hm⟩)
      · exact (congrArg (fun b : D.CableVisit j => (b.2.1 : ℕ))
          (show D.cableSuccessor j a = _ from dif_neg h)).trans rfl
      · exact (congrArg (fun b : D.CableVisit j => (b.2.2 : ℕ))
          (show D.cableSuccessor j a = _ from dif_neg h)).trans rfl
    rw [hn]
    exact (hslot (D.nextVisit v) k ⟨0, k.pos⟩).2

theorem visitPoint_last (v : Fin D.numCrossings × Bool) (k p : Fin m) [NeZero m]
    (hp : ¬ (p : ℕ) + 1 < m) :
    (D.visitPoint m v k p, D.outSlot v.1 v.2) =
      UnorientedDiagram.gridPort (v.1, D.outSlot v.1 v.2) k.rev := by
  obtain rfl : p = Fin.rev 0 := Fin.ext (by simp [Fin.val_rev]; omega)
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;>
    simp [visitPoint, outSlot, UnorientedDiagram.gridPort, h]

theorem visitPoint_first (v : Fin D.numCrossings × Bool) (k : Fin m) [NeZero m] :
    (D.visitPoint m v k ⟨0, k.pos⟩, D.inSlot v.1 v.2) =
      UnorientedDiagram.gridPort (v.1, D.inSlot v.1 v.2) k := by
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;>
    simp [visitPoint, inSlot, UnorientedDiagram.gridPort, h, Fin.ext_iff]

/-- An edge out of a grid of the cable follows the edge of the diagram. -/
theorem edge_gridPort_of_isOutgoing [NeZero m] {x : Fin D.numCrossings × Fin 4}
    (hx : D.isOutgoing x = true) (q : Fin m) (y : Fin (D.cable fun _ => m).numCrossings × Fin 4)
    (hy : Prod.map (D.gridEquiv m) id y = UnorientedDiagram.gridPort x q) :
    Prod.map (D.gridEquiv m) id ((D.cable fun _ => m).edge y) =
      UnorientedDiagram.gridPort (D.edge x) q.rev := by
  have hxo := D.outSlot_visitOfSlot hx
  have hlast : ¬ ((Fin.rev (0 : Fin m) : Fin m) : ℕ) + 1 < m := by simp [Fin.val_rev]; omega
  have hstart : Prod.map (D.gridEquiv m) id y =
      (D.visitPoint m (D.visitOfSlot x) q.rev (Fin.rev 0),
        D.outSlot (D.visitOfSlot x).1 (D.visitOfSlot x).2) := by
    rw [D.visitPoint_last m _ q.rev _ hlast, hxo, Fin.rev_rev]
    exact hy
  rw [D.edge_outSlot_grid m _ _ _ y hstart, dif_neg hlast, visitPoint_first]
  congr 1
  rw [show D.nextVisit (D.visitOfSlot x) = D.visitOfSlot (D.edge x) from
    congrArg (fun z => D.visitOfSlot (D.edge z)) hxo]
  exact D.inSlot_visitOfSlot (by rw [isOutgoing_edge, hx]; rfl)

/-- The cable with `m` parallels of every component is a grid cable. -/
theorem isGridCable_cable [NeZero m] :
    UnorientedDiagram.IsGridCable D.toUnorientedDiagram
      (D.cable fun _ => m).toUnorientedDiagram m := by
  have hm : 0 < m := Nat.pos_of_neZero m
  set C := D.cable fun _ => m
  refine ⟨?_, D.gridEquiv m, fun x p y hy => ?_, fun c a b a' ha y hy => ?_,
    fun c a b b' hb y hy => ?_⟩
  · show (∑ i ∈ univ.filter (fun i => ∀ v, D.componentAt v = i →
      D.crossedCopies (fun _ => m) v = 0), m) = _
    rw [sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr (Equiv.ofBijective (fun i => ⟨.inr i, fun v hv => nomatch hv⟩)
      ⟨fun i i' h => Sum.inr_injective (congrArg Subtype.val h), ?_⟩)).symm.trans
      (Fintype.card_fin _)
    rintro ⟨⟨S, hS⟩ | i, h⟩
    · exfalso
      obtain ⟨x, -, rfl⟩ := mem_image.1 hS
      cases ho : D.isOutgoing x
      · refine hm.ne' (h (D.visitOfSlot x) ?_)
        rw [componentAt, D.inSlot_visitOfSlot ho]
        rfl
      · refine hm.ne' (h (D.visitOfSlot x) ?_)
        have hopp : D.opposite ((D.visitOfSlot x).1, D.inSlot (D.visitOfSlot x).1 (D.visitOfSlot x).2) = x := by
          refine Eq.trans ?_ (D.outSlot_visitOfSlot ho)
          generalize D.visitOfSlot x = v
          obtain ⟨c, b⟩ := v
          cases b <;> cases hp : D.isPositive c <;>
            simp [UnorientedDiagram.opposite, inSlot, outSlot, hp]
        rw [componentAt, ← D.componentOf_opposite, hopp]
        rfl
    · exact ⟨i, rfl⟩
  · cases hx : D.isOutgoing x
    · obtain ⟨z, hz⟩ : ∃ z, Prod.map (D.gridEquiv m) id z =
          UnorientedDiagram.gridPort (D.edge x) p.rev :=
        ⟨Prod.map (D.gridEquiv m).symm id (UnorientedDiagram.gridPort (D.edge x) p.rev),
          by simp [Prod.map]⟩
      have h := D.edge_gridPort_of_isOutgoing m (by rw [isOutgoing_edge, hx]; rfl) _ z hz
      rw [D.edge_edge, Fin.rev_rev] at h
      have hzy : C.edge z = y :=
        ((D.gridEquiv m).prodCongr (Equiv.refl (Fin 4))).injective (h.trans hy.symm)
      rw [← hzy]
      exact (congrArg _ (C.edge_edge z)).trans hz
    · exact D.edge_gridPort_of_isOutgoing m hx p y hy
  · cases hp : D.isPositive c
    · obtain ⟨z, hz⟩ : ∃ z, Prod.map (D.gridEquiv m) id z = ((c, a', b), (3 : Fin 4)) :=
        ⟨Prod.map (D.gridEquiv m).symm id ((c, a', b), (3 : Fin 4)), by simp [Prod.map]⟩
      have hv : Prod.map (D.gridEquiv m) id z =
          (D.visitPoint m (c, true) b a'.rev, D.outSlot c true) := by
        simpa [visitPoint, outSlot, hp] using hz
      have h := D.edge_outSlot_grid m (c, true) b a'.rev z hv
      rw [dif_pos (by simp [Fin.val_rev]; omega)] at h
      have hzy : C.edge z = y := by
        refine ((D.gridEquiv m).prodCongr (Equiv.refl (Fin 4))).injective (h.trans ?_)
        refine Eq.trans ?_ hy.symm
        simp [visitPoint, inSlot, hp, Fin.ext_iff, Fin.val_rev]
        omega
      rw [← hzy]
      exact (congrArg _ (C.edge_edge z)).trans hz
    · have hv : Prod.map (D.gridEquiv m) id y =
          (D.visitPoint m (c, true) b.rev a, D.outSlot c true) := by
        simpa [visitPoint, outSlot, hp] using hy
      rw [D.edge_outSlot_grid m (c, true) b.rev a y hv, dif_pos (by omega)]
      simp [visitPoint, inSlot, hp, ha]
  · have hv : Prod.map (D.gridEquiv m) id y =
        (D.visitPoint m (c, false) a b, D.outSlot c false) := by
      simpa [visitPoint, outSlot] using hy
    rw [D.edge_outSlot_grid m (c, false) a b y hv, dif_pos (by omega)]
    simp [visitPoint, inSlot, hb]

end Canon.LinkDiagram
