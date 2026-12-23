import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionCounts

/-!
# Regions of a surface between two states, seams included

The two ends of a seam share their sides, so the regions of a surface between two states are the
classes of points that boundary curves and links generate.

## Main results

* `Canon.ClarkMorrisonWalker.four_mul_eulerChar_stateSurface_curves`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan Function LinkHomology Sum DisorientedSurface Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
  (join : EndPoint D D' → EndPoint D D' → Prop)

/-- Four times the Euler characteristic: eight for each class that curves and links generate,
less four for each curve and one for each side of a mark. -/
theorem four_mul_eulerChar_stateSurface_curves :
    4 * (stateSurface h join).eulerChar =
      8 * (Nat.card (Quotient (curvePoints B B' mate ⊔ EqvGen.setoid join)) : ℤ) -
        4 * Nat.card (Quotient (curvePoints B B' mate)) -
        Fintype.card (BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) := by
  have hregion : regionPoints B B' (seamJoin mate join) =
      curvePoints B B' mate ⊔ EqvGen.setoid join := by
    obtain ⟨hl, hr, -⟩ := (curvePoints_le_iff h).1 (le_sup_left (b := EqvGen.setoid join))
    refine le_antisymm (regionPoints_le_iff.2 ⟨hl, hr, ?_⟩)
      (sup_le (curvePoints_le_regionPoints h) (Setoid.eqvGen_le fun z z' hzz =>
        .rel _ _ (.inr (.inr ⟨_, _, isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, .inl hzz⟩))))
    rintro z z' (hj | ⟨x, rfl, rfl⟩)
    · exact le_sup_right (b := EqvGen.setoid join) (.rel _ _ hj)
    · exact le_sup_left (a := curvePoints B B' mate) (curvePoints_mate h x)
  rw [← stateSurface_seamJoin h (join := join),
    four_mul_eulerChar_stateSurface h (seamJoin mate join) regionPoints_seam,
        Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  rw [show Fintype.card (Quotient (regionPoints B B' (seamJoin mate join))) =
    Fintype.card (Quotient (curvePoints B B' mate ⊔ EqvGen.setoid join)) from
      Fintype.card_congr (Quotient.congrRight fun a b => by rw [hregion])]

end Canon.ClarkMorrisonWalker
