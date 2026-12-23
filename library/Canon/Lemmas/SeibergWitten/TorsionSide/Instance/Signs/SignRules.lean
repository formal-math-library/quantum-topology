/-
The signs of zeros against the chosen outward field of a piece.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardShift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignClosed

/-!
# The signs against the chosen outward field

A piece with a datum has outward fields which are the field along the ends from height `-1` on,
and one of them is chosen independently of the datum: the one that the signs of closings are read
against.  The signs of zeros against it are one or minus one, and without ends they are its parity
times the signs of the monopoles.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.Data.chosenSign`: the sign of a zero.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.isUnit_chosenSign`: it is a unit.
* `SeibergWitten.TorsionSide.TorusManifold.Data.chosenSign_mk_eq`,
  `SeibergWitten.TorsionSide.TorusManifold.exists_chosenSign_mk_eq`: the sign on a closed piece.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- **The sign of a zero against the chosen outward field**, that of the signs of closings.  The
field depends on the piece alone. -/
def Data.chosenSign (d : P.Data b) (z : d.Zero) : ℤ :=
  d.zeroSign (exists_outwardField_bound_le d.isFrame (-1)).choose z

/-- The sign of a zero is a unit. -/
theorem Data.isUnit_chosenSign (d : P.Data b) (z : d.Zero) : IsUnit (d.chosenSign z) :=
  Int.isUnit_iff_natAbs_eq.2 (d.natAbs_zeroSign _ z)

/-- **On a closed piece the sign of a zero is the parity of the chosen field times that of the
monopole.** -/
theorem Data.chosenSign_mk_eq (d : P.Data b) (hP : P.numEnds = 0)
    (h : ∃ Q : P.OutwardField, Q.bound ≤ -1)
    (p : EndSolution d.isFrame d.endField d.form d.reference) (c : Configuration d.isFrame)
    (hc : ∀ᵐ x ∂frameVolume d.frame,
      c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) :
    d.chosenSign (Quot.mk _ p) =
      (P.closedParity h.choose.toFun : ℤ) * monopoleSign d.isFrame p.1.1 c :=
  have := P.compactSpace_of_numEnds_eq_zero hP
  d.zeroSign_mk_eq_closedParity_mul _ hP p c hc

/-- **On a closed piece the sign of a zero is one sign of the piece times that of the monopole**,
for all data. -/
theorem exists_chosenSign_mk_eq (hP : P.numEnds = 0) :
    ∃ ε : ℤˣ, ∀ {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)
      (p : EndSolution d.isFrame d.endField d.form d.reference) (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        d.chosenSign (Quot.mk _ p) = (ε : ℤ) * monopoleSign d.isFrame p.1.1 c := by
  classical
  refine ⟨if h : ∃ Q : P.OutwardField, Q.bound ≤ -1 then P.closedParity h.choose.toFun else 1,
    fun d p c hc => ?_⟩
  rw [dif_pos (exists_outwardField_bound_le d.isFrame (-1))]
  exact d.chosenSign_mk_eq hP _ p c hc

end SeibergWitten.TorsionSide.TorusManifold

end
