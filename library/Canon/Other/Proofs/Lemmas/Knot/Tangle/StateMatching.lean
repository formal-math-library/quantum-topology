import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity

/-!
# The matchings of the states of a planar code in a strip

In every state of a planar code with `n` ends at the bottom and `m` at the top the arcs form a
planar matching from `n` to `m` points.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

variable {n m : ℕ} {D : UnorientedVirtualTangleDiagram (n + m)}

/-- The position round the boundary of the strip is the number of the end. -/
theorem boundaryPosition_eq (x : Fin n ⊕ Fin m) :
    PlanarMatching.boundaryPosition x = (stripBoundaryEquiv n m x : ℕ) := by
  rcases x with i | j <;>
    simp only [stripBoundaryEquiv, PlanarMatching.boundaryPosition_inl,
      PlanarMatching.boundaryPosition_inr, Equiv.trans_apply, Equiv.sumCongr_apply, map_inl,
      map_inr, Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The arcs of a state of a planar code, as a planar matching of the points of the strip. -/
def stripMatching (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) : PlanarMatching n m where
  partner x := (stripBoundaryEquiv n m).symm (D.stateOtherEnd B (stripBoundaryEquiv n m x))
  partner_involutive x := by simp [D.stateOtherEnd_stateOtherEnd]
  partner_ne x h := D.stateOtherEnd_ne B _ ((stripBoundaryEquiv n m).symm_apply_eq.1 h)
  noncrossing x y := by
    simp only [boundaryPosition_eq, Equiv.apply_symm_apply]
    rintro ⟨h₁, h₂, h₃⟩
    exact hD.stateOtherEnd_noncrossing B _ _ h₁ h₂ h₃

/-- Two ends lie on one arc of a state exactly when its matching pairs them. -/
theorem stateSetoid_stripBoundaryEquiv_iff (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings))
    {x y : Fin n ⊕ Fin m} :
    D.stateSetoid B (inr (stripBoundaryEquiv n m x)) (inr (stripBoundaryEquiv n m y)) ↔
      y = x ∨ y = (stripMatching hD B).partner x := by
  rw [stateSetoid_inr_iff, Equiv.apply_eq_iff_eq]
  exact or_congr_right (Equiv.eq_symm_apply _).symm

/-- A matching which joins only ends on one arc is the matching of the state. -/
theorem eq_stripMatching (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings))
    {P : PlanarMatching n m}
    (h : ∀ x, D.stateSetoid B (inr (stripBoundaryEquiv n m x))
      (inr (stripBoundaryEquiv n m (P.partner x)))) : P = stripMatching hD B :=
  PlanarMatching.ext (funext fun x =>
    ((stateSetoid_stripBoundaryEquiv_iff hD B).1 (h x)).resolve_left (P.partner_ne x))

end Canon.UnorientedVirtualTangleDiagram
