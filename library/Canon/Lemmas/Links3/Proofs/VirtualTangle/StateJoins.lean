import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Canon.Published3.VirtualTangle.Resolution

/-!
# The ends that a state of a tangle diagram joins

In a state of a code `D` the arcs join the ends in pairs; `D.StateJoins B` is this relation for the
state with the `1`-smoothing at the crossings in `B`.  It is the graph of the matching of the ends
`Published3.VirtualTangleDiagram.stateMatching` of the same state.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.ArcDiagram Canon.UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings))

/-- The arc or circle of a state on which a point of the diagram lies, the diagram being cut along
small circles around the crossings. -/
private def curve : SubstEnd (Fin D.numCrossings) (fun _ => 4) b (fun _ => Fin 0)
    (fun _ i => i.elim0) → Quotient (D.stateSetoid B)
  | .inl x => ⟦(slotEquiv _ b).symm x⟧
  | .inr ⟨c, .inl p⟩ => ⟦.inl (c, p)⟧
  | .inr ⟨_, .inr y⟩ => y.1.elim0

/-- **The arcs of a state** join the same ends. -/
theorem stateJoins_iff_stateMatching (i j : Fin b) :
    D.StateJoins B i j ↔
      (ofCode D).stateMatching (fun c : Fin D.numCrossings => decide (c ∈ B)) i = j := by
  have hI : IsEmpty (Σ _ : Fin (ofCode D).numCrossings, Fin 0) :=
    isEmpty_sigma.2 fun _ => inferInstance
  let E : ∀ _ : Fin D.numCrossings, ArcDiagram (Fin 0) (fun i => i.elim0) 4 := fun c =>
    (crossingSmoothing true (decide (c ∈ B))).toArcDiagram
  let k := (ofCode D).stateMatching (fun c : Fin D.numCrossings => decide (c ∈ B)) i
  have hk : (Sum.inl k : ArcEnd (Σ _ : Fin D.numCrossings, Fin 0) (fun x => x.2.elim0) b) =
      ((ofCode D).arcs.subst E).pair (.inl i) :=
    ((ofCode D).arcs.subst E).inl_outerPair i
  have hedge (x : D.Place) : (⟦D.edge x⟧ : Quotient (D.stateSetoid B)) = ⟦x⟧ :=
    Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl)))
  have hpair (x : D.Place) :
      curve D B (.inl ((ofCode D).arcs.pair (slotEquiv _ b x))) = ⟦x⟧ := by
    have h := congrArg (fun y => curve D B (.inl y)) (pair_slotEquiv D x)
    refine h.trans (Eq.trans ?_ (hedge x))
    exact congrArg (Quotient.mk _) ((slotEquiv _ b).symm_apply_apply _)
  have h : (⟦.inr k⟧ : Quotient (D.stateSetoid B)) = ⟦.inr i⟧ := by
    have h1 := congrArg (curve D B) (substIncl_subst_pair (ofCode D).arcs E (.inl i))
    rw [← hk] at h1
    refine h1.trans ((apply_through_eq (curve D B) ?_ _).trans (hpair (.inr i)))
    rintro ((q | ⟨c, p⟩) | ⟨c, (p | y)⟩) hw
    · exact absurd rfl hw
    · have hs : ∀ (a : Bool) (p : Fin 4), (if a then ![3, 2, 1, 0] p else ![1, 0, 3, 2] p) =
          (crossingSmoothing true a).pair p := by
        decide
      have hc : D.smoothPartner B (.inl (c, p)) =
          .inl (c, (crossingSmoothing true (decide (c ∈ B))).pair p) :=
        congrArg (fun q => Sum.inl (c, q)) ((if_congr (by simp) rfl rfl).trans (hs _ p))
      exact Quotient.sound (.symm _ _ (.rel _ _ (Or.inr hc)))
    · exact hpair (.inl (c, p))
    · exact y.1.elim0
  have hik : D.stateOtherEnd B i = k := (D.stateOtherEnd_eq_iff B).2 ((D.stateJoins_iff B).2
    ⟨fun h' => ((ofCode D).arcs.subst E).outerPair_ne i h'.symm, (Quotient.exact h).symm⟩)
  exact (D.stateOtherEnd_eq_iff B).symm.trans (Eq.congr_left hik)

end Published3.Links.VirtualTangleCode
