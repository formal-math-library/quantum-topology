import Canon.Other.Proofs.Lemmas.Knot.Flyping.Frame
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Mathlib.Data.Fintype.EquivFin

/-!
# The code of a frame

A frame on finitely many crossings is the code without free circles whose edges are those of the
frame. Frames that differ by a renumbering of crossings and an exchange of the two corners at some
of them have isomorphic codes, and the frame of an alternating code gives that code back.
-/

namespace Canon.Flyping

namespace Frame

variable {C C' : Type*}

/-- The slots of a crossing as the under ends (`false`) and over ends (`true`) of edges. -/
def slot : (C × Bool) × Bool ≃ C × Fin 4 where
  toFun z := if z.2 then overSlot z.1 else underSlot z.1
  invFun x := ((x.1, decide (x.2 = 2 ∨ x.2 = 3)), decide (x.2 = 1 ∨ x.2 = 3))
  left_inv := by rintro ⟨⟨c, i⟩, o⟩; cases i <;> cases o <;> rfl
  right_inv := by
    rintro ⟨c, s⟩
    match s with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

variable (F : Frame C)

/-- The other end of an edge. -/
def otherEnd : Equiv.Perm ((C × Bool) × Bool) :=
  Function.Involutive.toPerm
    (fun z => if z.2 then (F.under z.1, false) else (F.under.symm z.1, true)) fun z => by
    obtain ⟨k, o⟩ := z
    cases o <;> simp

@[simp] theorem otherEnd_true (k : C × Bool) : F.otherEnd (k, true) = (F.under k, false) := rfl

@[simp] theorem otherEnd_false (k : C × Bool) :
    F.otherEnd (k, false) = (F.under.symm k, true) := rfl

theorem otherEnd_otherEnd (z : (C × Bool) × Bool) : F.otherEnd (F.otherEnd z) = z :=
  Function.Involutive.toPerm_involutive _ z

variable [Fintype C]

/-- The slots with the crossings numbered. -/
noncomputable def numbering : (C × Bool) × Bool ≃ Fin (Fintype.card C) × Fin 4 :=
  slot.trans (Equiv.prodCongr (Fintype.equivFin C) (Equiv.refl _))

/-- The code of a frame. -/
noncomputable def code : UnorientedDiagram where
  numCrossings := Fintype.card C
  numFreeCircles := 0
  edge := (numbering (C := C)).permCongr F.otherEnd
  edge_edge x := by simp [Equiv.permCongr_apply, otherEnd_otherEnd]
  edge_ne x h := by
    rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply] at h
    revert h
    generalize (numbering (C := C)).symm x = z
    obtain ⟨k, o⟩ := z
    cases o <;> simp

theorem code_edge_numbering (z : (C × Bool) × Bool) :
    F.code.edge (numbering z) = numbering (F.otherEnd z) := by
  exact congrArg numbering (congrArg F.otherEnd (numbering.symm_apply_apply z))

/-- Turning at the far end of an edge follows the white face at an under end and the black face
at an over end. -/
theorem turn_edge_numbering (k : C × Bool) (o : Bool) :
    F.code.turn (F.code.edge (numbering (k, o))) =
      numbering (if o then (F.under k, true) else (F.whiteNext k, false)) := by
  rw [code_edge_numbering]
  cases o
  · rcases h : F.under.symm k with ⟨c, i⟩
    cases i <;> simp [whiteNext, h, numbering, slot, overSlot, underSlot,
      UnorientedDiagram.turn] <;> rfl
  · rcases h : F.under k with ⟨c, i⟩
    cases i <;> simp [h, numbering, slot, overSlot, underSlot,
      UnorientedDiagram.turn] <;> rfl

/-- Renumbering crossings, and exchanging the two corners at some of them, gives an isomorphic
code. -/
theorem isIso_code [Fintype C'] {G : Frame C'} (e : C ≃ C') (r : C → Bool)
    (h : ∀ k, G.under (e k.1, xor k.2 (r k.1)) =
      (e (F.under k).1, xor (F.under k).2 (r (F.under k).1))) : F.code.IsIso G.code := by
  let e' : Fin F.code.numCrossings ≃ Fin G.code.numCrossings :=
    ((Fintype.equivFin C).symm.trans e).trans (Fintype.equivFin C')
  refine UnorientedDiagram.isIso_iff.2 ⟨rfl, e', fun c => r ((Fintype.equivFin C).symm c),
    fun x => ?_⟩
  obtain ⟨⟨k, o⟩, rfl⟩ := (numbering (C := C)).surjective x
  let φ : (C × Bool) × Bool → (C' × Bool) × Bool :=
    fun z => ((e z.1.1, xor z.1.2 (r z.1.1)), z.2)
  have hφ : ∀ z, UnorientedDiagram.slotEquiv (D := F.code) (D' := G.code) e'
      (fun c => r ((Fintype.equivFin C).symm c)) (numbering z) = numbering (φ z) := by
    rintro ⟨⟨c, i⟩, o⟩
    have hc : ∀ s : Fin 4, numbering ((c, i), o) = (Fintype.equivFin C c, s) →
        numbering (φ ((c, i), o)) = (Fintype.equivFin C' (e c), s + if r c then 2 else 0) := by
      intro s hs
      have hs' := congrArg Prod.snd hs
      cases hr : r c <;> cases i <;> cases o <;>
        simp [φ, numbering, slot, overSlot, underSlot, hr] at hs' ⊢ <;> subst hs' <;> rfl
    have h₁ : numbering ((c, i), o) = (Fintype.equivFin C c, (numbering ((c, i), o)).2) := by
      cases i <;> cases o <;> rfl
    rw [hc _ h₁, h₁]
    exact congrArg (fun z => (Fintype.equivFin C' (e z),
      (numbering ((c, i), o)).2 + if r z then 2 else 0)) ((Fintype.equivFin C).symm_apply_apply c)
  rw [code_edge_numbering, hφ, hφ, code_edge_numbering]
  congr 1
  cases o
  · have h' := h (F.under.symm k)
    rw [F.under.apply_symm_apply] at h'
    simp [φ, ← h']
  · simp [φ, h]

/-- Reversing the edges turns the code over: slots `z` become `1 - z`. -/
theorem code_edge_symm (c : Fin F.code.numCrossings) (z : Fin 4) :
    (Frame.mk F.under.symm).code.edge ((c, 1 - z) : Fin (Fintype.card C) × Fin 4) =
      ((F.code.edge (c, z)).1, 1 - (F.code.edge (c, z)).2) := by
  have hT : ∀ w : (C × Bool) × Bool,
      numbering (w.1, !w.2) = ((numbering w).1, 1 - (numbering w).2) := by
    rintro ⟨⟨d, i⟩, o⟩
    cases i <;> cases o <;> exact Prod.ext rfl (by simp [numbering, slot, overSlot, underSlot])
  obtain ⟨⟨k, o⟩, hw⟩ := (numbering (C := C)).surjective (c, z)
  have hx : ((c, 1 - z) : Fin (Fintype.card C) × Fin 4) = numbering (k, !o) := by
    simp [hT (k, o), hw]
  rw [hx, code_edge_numbering]
  refine Eq.trans ?_ ((hT (F.otherEnd (k, o))).trans
    (congrArg (fun w : Fin (Fintype.card C) × Fin 4 => (w.1, 1 - w.2))
      ((F.code_edge_numbering (k, o)).symm.trans (congrArg F.code.edge hw))))
  cases o <;> rfl

end Frame

/-- The frame of an alternating code without free circles gives that code back. -/
theorem isIso_code_ofDiagram {D : UnorientedDiagram} (h : D.IsAlternating)
    (h₀ : D.numFreeCircles = 0) : D.IsIso (Frame.ofDiagram h).code := by
  refine UnorientedDiagram.isIso_iff.2 ⟨h₀, Fintype.equivFin _, fun _ => false, fun x => ?_⟩
  have hφ : ∀ y : Fin D.numCrossings × Fin 4, UnorientedDiagram.slotEquiv
      (D' := (Frame.ofDiagram h).code) (Fintype.equivFin _) (fun _ => false) y =
        Frame.numbering (Frame.slot.symm y) := fun y => by
    simp [UnorientedDiagram.slotEquiv, Frame.numbering]
    rfl
  rw [hφ, hφ, Frame.code_edge_numbering]
  congr 1
  rw [Equiv.symm_apply_eq]
  obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective x
  cases o
  · obtain ⟨l, rfl⟩ := (Frame.ofDiagram h).under.surjective k
    rw [Equiv.symm_apply_apply, Frame.otherEnd_false, Equiv.symm_apply_apply]
    show D.edge (Frame.underSlot ((Frame.ofDiagram h).under l)) = Frame.overSlot l
    rw [← Frame.edge_ofDiagram h l, D.edge_edge]
  · rw [Equiv.symm_apply_apply, Frame.otherEnd_true]
    exact Frame.edge_ofDiagram h k

end Canon.Flyping
