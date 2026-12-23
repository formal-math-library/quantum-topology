import Canon.Lemmas.Links3.Proofs.VirtualTangle.StateJoins
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Published3.VirtualTangle.Wire

/-!
# The pairings of the ends of a tangle code

A pairing of the slots at the crossings of a code joins the ends of the code in pairs,
`Canon.UnorientedVirtualTangleDiagram.IsPartner.endPairing`.  The proofs take the pairing of a state
and the one of the strands that pass through the crossings.  The first gives the official matching
of the ends in this state, the second the official skeleton of the diagram.

## Main results

* `Published3.Links.VirtualTangleCode.endPairing_eq_stateMatching`
* `Published3.Links.VirtualTangleCode.endPairing_eq_skeleton`
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.ArcDiagram Canon Canon.UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b) (Q : EndPairing b) (i : Fin b)

/-- **The pairing of a state** is the official matching of the ends. -/
theorem endPairing_eq_stateMatching (B : Finset (Fin D.numCrossings)) :
    ((D.isPartner_smoothPartner B).endPairing Q).1 i =
      (ofCode D).stateMatching (fun c : Fin D.numCrossings => decide (c ∈ B)) i :=
  ((stateJoins_iff_stateMatching D B i _).1 ((D.stateJoins_iff B).2
    ⟨(((D.isPartner_smoothPartner B).endPairing Q).2.2 i).symm,
      (D.isPartner_smoothPartner B).rel_endPairing Q i⟩)).symm

/-- The strand on which a point of the diagram lies, the diagram being cut along small circles
around the crossings. -/
private def strand : SubstEnd (Fin D.numCrossings) (fun _ => 4) b (fun _ => Fin 0)
    (fun _ _ => 0) → Quotient (generatedSetoid D.edge D.opposite)
  | .inl x => ⟦(slotEquiv _ b).symm x⟧
  | .inr ⟨c, .inl p⟩ => ⟦.inl (c, p)⟧
  | .inr ⟨_, .inr y⟩ => y.1.elim0

/-- **The pairing of the strands** is the one of the official skeleton. -/
theorem endPairing_eq_skeleton :
    (D.isPartner_opposite.endPairing Q).1 i = (ofCode D).skeleton.outerPair i := by
  have hI : IsEmpty (Σ _ : Fin (ofCode D).numCrossings, Fin 0) :=
    isEmpty_sigma.2 fun _ => inferInstance
  let S := (ofCode D).arcs.subst fun _ => VirtualTangleDiagram.crossingSkeleton
  have hk : S.pair (.inl i) = .inl (S.outerPair i) := (S.inl_outerPair i).symm
  have hS : (ofCode D).skeleton.outerPair i = S.outerPair i :=
    Sum.inl_injective (((ofCode D).skeleton.inl_outerPair i).trans (congrArg (reindexEnd _) hk))
  have hpair (x : D.Place) :
      strand D (.inl ((ofCode D).arcs.pair (slotEquiv _ b x))) = ⟦x⟧ := by
    refine (congrArg (fun y => strand D (.inl y)) (pair_slotEquiv D x)).trans ?_
    exact (congrArg (Quotient.mk _) ((slotEquiv _ b).symm_apply_apply _)).trans
      (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))
  have h : (⟦.inr (S.outerPair i)⟧ : Quotient (generatedSetoid D.edge D.opposite)) = ⟦.inr i⟧ := by
    have h1 := congrArg (strand D) (substIncl_subst_pair (ofCode D).arcs
      (fun _ => VirtualTangleDiagram.crossingSkeleton) (.inl i))
    rw [hk] at h1
    refine h1.trans ((apply_through_eq (strand D) ?_ _).trans (hpair (.inr i)))
    rintro ((q | ⟨c, p⟩) | ⟨c, (p | y)⟩) hw
    · exact absurd rfl hw
    · exact Quotient.sound (.symm _ _ (.rel _ _ (Or.inr rfl)))
    · exact hpair (.inl (c, p))
    · exact y.1.elim0
  rw [hS]
  exact (D.isPartner_opposite.existsUnique_end Q i).unique
    ⟨(D.isPartner_opposite.endPairing Q).2.2 i, D.isPartner_opposite.rel_endPairing Q i⟩
    ⟨S.outerPair_ne i, (Quotient.exact h).symm⟩

end Published3.Links.VirtualTangleCode
