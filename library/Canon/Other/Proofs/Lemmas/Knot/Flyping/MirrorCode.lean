import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlypeMirror
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FrameCode
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet

/-!
# Mirrored frames and their codes

The code of a mirrored frame is the mirrored code, and a flype equivalence between mirrored codes
gives one between the codes. Mirroring exchanges the numbers of black and white faces and keeps
a frame spherical and reduced, a code planar, connected and reduced.

## Main results

* `Canon.Flyping.Frame.isIso_code_mirror`
* `Canon.UnorientedDiagram.FlypeEquiv.of_mirror`
-/

namespace Canon

namespace Flyping.Frame

variable {C : Type*} [Fintype C] (G : Frame C)

/-- The code of a mirrored frame is the mirrored code. -/
theorem isIso_code_mirror : G.mirror.code.IsIso G.code.mirror := by
  have hν : ∀ z : (C × Bool) × Bool,
      ((numbering z).1, (numbering z).2 + 1) =
        numbering (if z.2 then Frame.flip z.1 else z.1, !z.2) := by
    rintro ⟨⟨c, i⟩, o⟩
    cases i <;> cases o <;> exact Prod.ext rfl (by simp [numbering, slot, overSlot, underSlot])
  refine UnorientedDiagram.isIso_iff.2 ⟨rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
  obtain ⟨⟨k, o⟩, rfl⟩ := (numbering (C := C)).surjective x
  rw [code_edge_numbering]
  simp only [UnorientedDiagram.slotEquiv, Bool.false_eq_true, if_false, add_zero]
  show (numbering (G.mirror.otherEnd (k, o))) =
    (G.code.rotateSlots fun _ => 1).symm (G.code.edge (G.code.rotateSlots (fun _ => 1) (numbering (k, o))))
  refine (Equiv.eq_symm_apply (G.code.rotateSlots fun _ => 1)).2 ?_
  refine Eq.trans (hν _) (Eq.trans ?_ (congrArg G.code.edge (hν (k, o))).symm)
  rw [code_edge_numbering]
  congr 1
  cases o <;> simp [Frame.mirror]

omit [Fintype C] in
/-- The classes of black corners of the mirrored frame are the flipped white ones. -/
theorem eqvGen_mirror_under (a b : C × Bool) :
    Relation.EqvGen (fun a b => G.mirror.under a = b) (Frame.flip a) (Frame.flip b) ↔
      Relation.EqvGen (fun a b => G.whiteNext a = b) a b := by
  have h : ∀ (f g : Equiv.Perm (C × Bool)), (∀ x, Frame.flip (f x) = g (Frame.flip x)) →
      ∀ a b, Relation.EqvGen (fun a b => f a = b) a b →
        Relation.EqvGen (fun a b => g a = b) (Frame.flip a) (Frame.flip b) := fun f g hfg a b hab =>
    by
      induction hab with
      | rel a b hab => exact .rel _ _ (by rw [← hfg, hab])
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  refine ⟨fun hab => ?_, h _ _ (fun x => by simp [Frame.mirror, Frame.whiteNext]) a b⟩
  have := h G.mirror.under G.whiteNext (fun x => by simp [Frame.mirror, Frame.whiteNext]) _ _ hab
  simpa using this

omit [Fintype C] in
/-- Mirroring turns white faces black. -/
theorem numBlack_mirror : G.mirror.numBlack = G.numWhite :=
  (Nat.card_congr (Quotient.congr Frame.flip fun a b => (G.eqvGen_mirror_under a b).symm)).symm

omit [Fintype C] in
/-- Mirroring turns black faces white. -/
theorem numWhite_mirror : G.mirror.numWhite = G.numBlack := by
  simp only [numWhite, numBlack, mirror_whiteNext]

variable {G}

/-- A mirrored spherical frame is spherical. -/
theorem IsSpherical.mirror (h : G.IsSpherical) : G.mirror.IsSpherical := by
  refine ⟨?_, by rw [numBlack_mirror, numWhite_mirror, add_comm, h.2]⟩
  suffices Relation.EqvGen.setoid (fun k l => G.mirror.under k = l ∨ flip k = l) =
      Relation.EqvGen.setoid (fun k l => G.under k = l ∨ flip k = l) by
    rw [classCount, this]; exact h.1
  refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
  · rintro a _ (rfl | rfl)
    · refine .trans _ (flip a) _ (.rel _ _ (.inr rfl)) (.symm _ _ (.rel _ _ (.inl ?_)))
      simp [Frame.mirror]
    · exact .rel _ _ (.inr rfl)
  · rintro a _ (rfl | rfl)
    · refine .trans _ (flip (G.under a)) _ (.symm _ _ (.rel _ _ (.inl ?_)))
        (.symm _ _ (.rel _ _ (.inr rfl)))
      simp [Frame.mirror]
    · exact .rel _ _ (.inr rfl)

omit [Fintype C] in
/-- A mirrored reduced frame is reduced. -/
theorem IsReduced.mirror (h : G.IsReduced) : G.mirror.IsReduced := fun k =>
  ⟨fun hk => (h (flip k)).2 ((G.eqvGen_mirror_under _ _).1 (by simpa using hk)), by
    rw [mirror_whiteNext]; exact (h k).1⟩

end Flyping.Frame

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- Switching every crossing keeps connectedness. -/
theorem isConnected_mirror_iff : D.mirror.IsConnected ↔ D.IsConnected := by
  have h : numClassesUnder D.mirror.edge D.mirror.turn = numClassesUnder D.edge D.turn :=
    numClassesUnder_congr (D.rotateSlots fun _ => 1) (fun x => Equiv.apply_symm_apply _ _)
      fun x => Prod.ext rfl (add_right_comm _ _ _)
  show numClassesUnder D.mirror.edge D.mirror.turn + _ = 1 ↔ _
  rw [h]
  rfl

/-- Switching every crossing keeps a code reduced. -/
theorem isReduced_mirror_iff : D.mirror.IsReduced ↔ D.IsReduced := by
  have h : numClassesUnder D.mirror.edge D.mirror.turn = numClassesUnder D.edge D.turn :=
    numClassesUnder_congr (D.rotateSlots fun _ => 1) (fun x => Equiv.apply_symm_apply _ _)
      fun x => Prod.ext rfl (add_right_comm _ _ _)
  have h' : ∀ c, numClassesUnder D.mirror.edge (D.mirror.turnExcept c) =
      numClassesUnder D.edge (D.turnExcept c) := fun c =>
    numClassesUnder_congr (D.rotateSlots fun _ => 1) (fun x => Equiv.apply_symm_apply _ _)
      fun x => by
        by_cases hx : x.1 = c
        · exact (congrArg (D.rotateSlots fun _ => 1) (if_pos hx)).trans (if_pos hx).symm
        · refine (congrArg (D.rotateSlots fun _ => 1) (if_neg hx)).trans
            (Eq.trans ?_ (if_neg hx).symm)
          exact Prod.ext rfl (add_right_comm _ _ _)
  refine forall_congr' fun c => not_congr ?_
  show numClassesUnder D.mirror.edge D.mirror.turn < _ ↔ _
  rw [h, h' c]
  rfl

/-- Two quarter turns at each crossing are a half turn. -/
theorem isIso_mirror_mirror (D : UnorientedDiagram) : D.mirror.mirror.IsIso D := by
  refine ⟨rfl, Equiv.refl _, fun _ => true, fun x => ?_⟩
  obtain ⟨c, s⟩ := x
  have slot : ∀ t : Fin 4, t + 1 + 1 = t + 2 ∧ t - 1 - 1 + 2 = t := by decide
  show ((D.edge (c, s + 1 + 1)).1, (D.edge (c, s + 1 + 1)).2 - 1 - 1 + 2) = D.edge (c, s + 2)
  rw [(slot s).1, (slot _).2]

/-- Diagrams with flype-related mirror images are flype-related. -/
theorem FlypeEquiv.of_mirror (h : D.mirror.FlypeEquiv D'.mirror) : D.FlypeEquiv D' :=
  h.mirror.of_isIso D.isIso_mirror_mirror D'.isIso_mirror_mirror

end UnorientedDiagram

end Canon
