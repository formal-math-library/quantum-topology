import Canon.Other.Proofs.Knot.Diagram.Cable
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso

/-!
# Symmetries between oriented diagrams, read on visits

An oriented diagram is determined by the signs of its crossings and by the order of the visits.
Renumbering, switching, mirroring and reversal all carry the crossings of one diagram to those of
another, exchange or keep the two layers at each crossing, and keep or reverse the order of the
visits.
-/

namespace Canon.LinkDiagram

variable (D D' : LinkDiagram)

/-- The edges of a diagram are those that the order of its visits defines. -/
theorem slotEquiv_edge (x : Fin D.numCrossings × Fin 4) :
    slotEquiv D.isPositive (D.edge x) = endSwap D.nextVisit (slotEquiv D.isPositive x) := by
  have hs : ∀ y, slotEquiv D.isPositive y = (D.visitOfSlot y, D.isOutgoing y) := by
    rintro ⟨c, s⟩
    fin_cases s <;> simp [slotEquiv, visitOfSlot, isOutgoing]
  rw [hs, hs, isOutgoing_edge]
  cases h : D.isOutgoing x
  · refine Prod.ext ?_ rfl
    show _ = D.nextVisit.symm (D.visitOfSlot x)
    conv_lhs => rw [← D.inSlot_visitOfSlot h]
    rfl
  · refine Prod.ext ?_ rfl
    show _ = D.nextVisit (D.visitOfSlot x)
    conv_lhs => rw [← D.outSlot_visitOfSlot h]
    rfl

/-- The order of the visits of a diagram built from such an order. -/
theorem nextVisit_ofSuccessor {n : ℕ} (pos : Fin n → Bool) (free : ℕ)
    (σ : Equiv.Perm (Fin n × Bool)) : (ofSuccessor pos free σ).nextVisit = σ := by
  refine Equiv.ext fun v => ?_
  have h := (ofSuccessor pos free σ).slotEquiv_edge ((slotEquiv pos).symm (v, true))
  change slotEquiv pos ((slotEquiv pos).symm (endSwap σ (slotEquiv pos ((slotEquiv pos).symm (v, true))))) =
    endSwap _ (slotEquiv pos ((slotEquiv pos).symm (v, true))) at h
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

/-- A correspondence of crossings that exchanges the layers and the signs at the crossings where
`u` holds and reverses the order of the visits when `r` holds. -/
structure Symmetry (u : Fin D.numCrossings → Bool) (r : Bool) where
  /-- The correspondence of the crossings. -/
  crossingEquiv : Fin D.numCrossings ≃ Fin D'.numCrossings
  numFreeCircles_eq : D.numFreeCircles = D'.numFreeCircles
  isPositive_eq : ∀ c, D'.isPositive (crossingEquiv c) = xor (D.isPositive c) (u c)
  nextVisit_eq : ∀ v : Fin D.numCrossings × Bool,
    (crossingEquiv (D.nextVisit v).1, xor (D.nextVisit v).2 (u (D.nextVisit v).1)) =
      (if r then D'.nextVisit.symm else D'.nextVisit) (crossingEquiv v.1, xor v.2 (u v.1))

namespace Symmetry

variable {D D'} {u : Fin D.numCrossings → Bool} {r : Bool} (h : Symmetry D D' u r)

/-- The exchange of the two truth values when `u` holds. -/
def boolPerm (u : Bool) : Equiv.Perm Bool :=
  Function.Involutive.toPerm (fun b => xor b u) fun b => by cases u <;> simp

/-- The visit that corresponds to a visit. -/
def visitMap : Fin D.numCrossings × Bool ≃ Fin D'.numCrossings × Bool :=
  (Equiv.prodShear (Equiv.refl _) fun c => boolPerm (u c)).trans
    (h.crossingEquiv.prodCongr (Equiv.refl Bool))

theorem visitMap_apply (v : Fin D.numCrossings × Bool) :
    h.visitMap v = (h.crossingEquiv v.1, xor v.2 (u v.1)) := rfl

theorem visitMap_nextVisit (v : Fin D.numCrossings × Bool) :
    h.visitMap (D.nextVisit v) =
      (if r then D'.nextVisit.symm else D'.nextVisit) (h.visitMap v) :=
  h.nextVisit_eq v

/-- The slot that corresponds to a slot: the same end of the corresponding visit, or the other
end when the order is reversed. -/
def slotMap : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
  (slotEquiv D.isPositive).trans ((h.visitMap.prodCongr (boolPerm r)).trans
    (slotEquiv D'.isPositive).symm)

theorem slotMap_edge (x : Fin D.numCrossings × Fin 4) :
    h.slotMap (D.edge x) = D'.edge (h.slotMap x) := by
  refine (slotEquiv D'.isPositive).injective ?_
  rw [slotEquiv_edge, slotMap, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, slotEquiv_edge]
  generalize slotEquiv D.isPositive x = e
  obtain ⟨v, o⟩ := e
  have h1 := h.visitMap_nextVisit v
  have h2 := h.visitMap_nextVisit (D.nextVisit.symm v)
  rw [Equiv.apply_symm_apply] at h2
  cases r <;> cases o <;> simp [endSwap, boolPerm, h1, h2]

theorem slotMap_apply (c : Fin D.numCrossings) (s : Fin 4) :
    h.slotMap (c, s) = (h.crossingEquiv c,
      s + if u c then (if D.isPositive c = r then 3 else 1) else (if r then 2 else 0)) := by
  have hp := h.isPositive_eq c
  simp only [slotMap, visitMap, boolPerm, slotEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Equiv.prodCongr_apply, Prod.map_apply, hp, Equiv.prodShear_apply,
    Equiv.refl_apply, Function.Involutive.coe_toPerm]
  cases D.isPositive c <;> cases u c <;> cases r <;> fin_cases s <;> simp

theorem slotMap_opposite (x : Fin D.numCrossings × Fin 4) :
    h.slotMap (D.opposite x) = D'.opposite (h.slotMap x) := by
  obtain ⟨c, s⟩ := x
  simp only [UnorientedDiagram.opposite, h.slotMap_apply, Prod.mk.injEq, true_and]
  exact add_right_comm _ _ _

/-- A slot at which a visit is entered goes to one on the same component as the entering slot of
the corresponding visit. -/
theorem componentOf_slotMap_inSlot (v : Fin D.numCrossings × Bool) :
    D'.componentOf (h.slotMap (v.1, D.inSlot v.1 v.2)) = D'.componentAt (h.visitMap v) := by
  obtain ⟨c, b⟩ := v
  have hp := h.isPositive_eq c
  rw [componentAt, h.visitMap_apply]
  have key : h.slotMap (c, D.inSlot c b) = (h.crossingEquiv c, D'.inSlot (h.crossingEquiv c) (xor b (u c))) ∨
      h.slotMap (c, D.inSlot c b) =
        D'.opposite (h.crossingEquiv c, D'.inSlot (h.crossingEquiv c) (xor b (u c))) := by
    simp only [h.slotMap_apply, inSlot, UnorientedDiagram.opposite, hp, Prod.mk.injEq, true_and]
    clear hp
    generalize D.isPositive c = p
    generalize u c = e
    cases p <;> cases b <;> cases e <;> cases r <;> decide
  rcases key with k | k <;> rw [k]
  exact D'.componentOf_opposite _

/-- A correspondence of crossings with the signs of a symmetry that carries the edges slot by
slot is a symmetry. -/
def ofEdge (u : Fin D.numCrossings → Bool) (r : Bool) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hfree : D.numFreeCircles = D'.numFreeCircles)
    (hpos : ∀ c, D'.isPositive (e c) = xor (D.isPositive c) (u c))
    (hedge : ∀ x : Fin D.numCrossings × Fin 4,
      (e (D.edge x).1, (D.edge x).2 + if u (D.edge x).1 then (if D.isPositive (D.edge x).1 = r then 3 else 1)
        else if r then 2 else 0) =
        D'.edge (e x.1, x.2 + if u x.1 then (if D.isPositive x.1 = r then 3 else 1)
          else if r then 2 else 0)) :
    Symmetry D D' u r where
  crossingEquiv := e
  numFreeCircles_eq := hfree
  isPositive_eq := hpos
  nextVisit_eq v := by
    have key : ∀ x : Fin D.numCrossings × Fin 4, slotEquiv D'.isPositive (e x.1,
        x.2 + if u x.1 then (if D.isPositive x.1 = r then 3 else 1) else if r then 2 else 0) =
        ((e (slotEquiv D.isPositive x).1.1,
          xor (slotEquiv D.isPositive x).1.2 (u (slotEquiv D.isPositive x).1.1)),
          xor (slotEquiv D.isPositive x).2 r) := by
      rintro ⟨c, s⟩
      have hp := hpos c
      simp only [slotEquiv, Equiv.coe_fn_mk, hp]
      cases D.isPositive c <;> cases u c <;> cases r <;> fin_cases s <;> rfl
    have h := congrArg (slotEquiv D'.isPositive) (hedge ((slotEquiv D.isPositive).symm (v, true)))
    rw [D'.slotEquiv_edge, key, key, D.slotEquiv_edge, Equiv.apply_symm_apply] at h
    cases r <;> simpa [endSwap] using congrArg Prod.fst h

/-- An isomorphism of oriented diagrams is a symmetry that keeps layers and order. -/
theorem nonempty_of_isIso (h : D.IsIso D') : Nonempty (Symmetry D D' (fun _ => false) false) := by
  obtain ⟨hfree, e, hpos, hedge⟩ := h
  exact ⟨ofEdge (fun _ => false) false e hfree (fun c => by simp [hpos c])
    fun x => by simpa [Prod.map] using hedge x⟩

/-- The mirror image exchanges the layers and keeps the order of the visits. -/
def ofMirror (D : LinkDiagram) : Symmetry D D.mirror (fun _ => true) false :=
  ofEdge (fun _ => true) false (Equiv.refl _) rfl (fun c => (Bool.xor_true _).symm) fun x => by
    have hk : ∀ y : Fin D.numCrossings × Fin 4,
        (D.rotateSlots fun c => if D.isPositive c then 3 else 1).symm y =
          (y.1, y.2 + if D.isPositive y.1 = false then 3 else 1) := by
      rintro ⟨c, s⟩
      show (c, s - if D.isPositive c then 3 else 1) = _
      cases D.isPositive c <;> fin_cases s <;> rfl
    show _ = (D.rotateSlots fun c => if D.isPositive c then 3 else 1).symm (D.edge
      (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) _))
    refine Eq.trans (hk (D.edge x)).symm ?_
    refine congrArg (fun y => (D.rotateSlots _).symm (D.edge y)) ?_
    exact ((Equiv.apply_symm_apply _ _).symm.trans (congrArg _ (hk x)))

/-- Reversing every component keeps the layers and reverses the order of the visits. -/
def ofReverse (D : LinkDiagram) : Symmetry D D.reverse (fun _ => false) true :=
  ofEdge (fun _ => false) true (Equiv.refl _) rfl (fun c => (Bool.xor_false _).symm) fun x => by
    have hk : ∀ y : Fin D.numCrossings × Fin 4,
        (D.rotateSlots fun _ => 2).symm y = (y.1, y.2 + 2) := by
      rintro ⟨c, s⟩
      show (c, s - 2) = _
      fin_cases s <;> rfl
    show _ = (D.rotateSlots fun _ => 2).symm (D.edge (D.rotateSlots (fun _ => 2) _))
    refine Eq.trans (hk (D.edge x)).symm ?_
    refine congrArg (fun y => (D.rotateSlots _).symm (D.edge y)) ?_
    exact ((Equiv.apply_symm_apply _ _).symm.trans (congrArg _ (hk x)))

end Symmetry

end Canon.LinkDiagram
