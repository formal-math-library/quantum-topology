import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.TangleMoves

/-!
# Oriented tangles on codes

The official tangles `BarNatan.OrientedTangle` are oriented tangle diagrams up to Reidemeister
moves. The proofs work with the classes `Canon.VirtualTangleDiagram.OfString` of labelled diagrams
whose codes differ by moves.

## Main results

* `Published3.Links.OrientedTangle.representsSameTangle_of_mk_eq`: diagrams of one official tangle
  have codes that represent the same tangle.
* `Published3.Links.OrientedTangle.toOfString`: the tangle of the proofs that an official tangle is.
* `Published3.Links.OrientedTangle.toOfString_surjective`: every tangle of the proofs arises.
-/

namespace Published3.Links.OrientedTangle

open BarNatan BarNatan.ArcDiagram Canon Function
open OrientedTangleDiagram (RMove)


section Tangles

open VirtualTangleDiagram (OfString tangleSetoid)
open LabelledDiagram (toTangleDiagram exists_toTangleDiagram_eq isOrientedCodeOf_toTangleDiagram)

variable {s : List Bool}

/-- **Diagrams of one official tangle have codes that represent the same tangle.** -/
theorem representsSameTangle_of_mk_eq {T T' : OrientedTangleDiagram s}
    (h : OrientedTangle.mk T = OrientedTangle.mk T') :
    (orientedCode T).RepresentsSameTangle (orientedCode T') := by
  have key : ∀ T T', Relation.EqvGen (fun T T' : OrientedTangleDiagram s => T.Iso T' ∨ RMove T T')
      T T' → (orientedCode T).MoveEquiv (orientedCode T') := fun T T' h => by
    induction h with
    | rel T T' h => exact .rel _ _ (h.imp isIso_orientedCode reidemeisterStep_of_rMove)
    | refl T => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact key T T' (Quot.eqvGen_exact h)

/-- A labelled diagram has the code of the official diagram that it draws. -/
theorem isIso_code {T : OrientedTangleDiagram s} {L : VirtualTangleDiagram.LabelledDiagram s.get}
    (h : toTangleDiagram L = TangleSpace.mkOriented false T) :
    (orientedCode T).IsIso L.code := by
  obtain ⟨T', hT', hL⟩ := isOrientedCodeOf_toTangleDiagram L
  exact (isIso_orientedCode
    (TangleSpace.mkOriented_false_eq_iff.1 (h.symm.trans hT'.symm))).trans hL

/-- **Official tangles are tangles of the proofs**: the tangle of a diagram goes to the class of its
labelled diagrams. -/
noncomputable def toOfString : OrientedTangle s → OfString s.get :=
  Quot.lift (fun T => Quotient.mk _ (exists_toTangleDiagram_eq T).choose)
    fun T T' h => Quotient.sound (s := tangleSetoid s.get) <| by
      have hT := isIso_code (exists_toTangleDiagram_eq T).choose_spec
      have hT' := isIso_code (exists_toTangleDiagram_eq T').choose_spec
      exact .trans _ _ _ (.symm _ _ (.rel _ _ (.inl hT))) (.trans _ _ _
        (representsSameTangle_of_mk_eq (Quot.sound h)) (.rel _ _ (.inl hT')))

/-- The labelled diagrams of an official diagram represent the tangle of that diagram. -/
theorem toOfString_mk {T : OrientedTangleDiagram s} {L : VirtualTangleDiagram.LabelledDiagram s.get}
    (h : toTangleDiagram L = TangleSpace.mkOriented false T) :
    toOfString (OrientedTangle.mk T) = (Quotient.mk _ L : OfString s.get) :=
  Quotient.sound (s := tangleSetoid s.get) (.rel _ _ (.inl
    ((isIso_code (exists_toTangleDiagram_eq T).choose_spec).symm.trans (isIso_code h))))

/-- Every tangle of the proofs is an official one. -/
theorem toOfString_surjective : Surjective (toOfString (s := s)) := fun x => by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep x
  obtain ⟨T, hT, -⟩ := isOrientedCodeOf_toTangleDiagram L
  exact ⟨OrientedTangle.mk T, toOfString_mk hT.symm⟩

end Tangles

end Published3.Links.OrientedTangle
