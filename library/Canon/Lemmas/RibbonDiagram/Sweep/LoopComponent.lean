import Canon.Lemmas.RibbonDiagram.Sweep.Pairing
import Canon.Lemmas.RibbonDiagram.Sweep.Code

/-!
# The component of the loop of a curl

The loop of a curl lies on the component of the arc that arrives at the curl.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-- When every arc has two ends with opposite marks, two different darts at which the same
numbered arc ends are the two ends of that arc: each is the other end of the arc at the
other. -/
theorem edge_eq_of_rawArc_eq (h : Paired s 0) {d e : Fin s.crossings.length × ZMod 4}
    (hde : d ≠ e) (hc : s.rawArc d = s.rawArc e) : s.edge e = d := by
  have harc : s.arcAt d = s.arcAt e := congrArg s.name hc
  obtain ⟨-, h2, h3⟩ := edge_spec h e
  refine dart_eq_of_paired h (h2.trans harc.symm) ?_
  rw [h3]
  cases hd : s.out d <;> cases he : s.out e <;> first | rfl | skip
  · exact absurd (dart_eq_of_paired h harc (hd.trans he.symm)) hde
  · exact absurd (dart_eq_of_paired h harc (hd.trans he.symm)) hde

/-- The loop of a curl lies on the component of the arc that arrives at the curl. -/
theorem componentOf_loop
    (hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hdraw : drawAll (es ++ [SweepEvent.cap 0]) emptyPicture = ([], s))
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (c : Fin s.crossings.length) (hc : s.rawArc (c, 1) = s.rawArc (c, 2)) :
    (s.diagram h₁ h₂ hχ).componentOf (c, 1) = (s.diagram h₁ h₂ hχ).componentOf (c, 0) ∧
      (s.diagram h₁ h₂ hχ).componentOf (c, 2) = (s.diagram h₁ h₂ hχ).componentOf (c, 0) := by
  have hreach := reach_drawAll Reach.init (es ++ [SweepEvent.cap 0]) hfit
  rw [hdraw] at hreach
  have hp : Paired s 0 := hreach.paired
  have h12 : ((c, 1) : Fin s.crossings.length × ZMod 4) ≠ (c, 2) := fun h =>
    absurd (show (1 : ZMod 4) = 2 from congrArg Prod.snd h) (by decide)
  have hedge : s.edge (c, 2) = (c, 1) := edge_eq_of_rawArc_eq hp h12 hc
  have h20 : (s.diagram h₁ h₂ hχ).componentOf (c, 2) = (s.diagram h₁ h₂ hχ).componentOf (c, 0) :=
    congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inr rfl))))
  refine ⟨Eq.trans ?_ h20, h20⟩
  exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ (Or.inl hedge.symm))))

end RibbonDiagramB
