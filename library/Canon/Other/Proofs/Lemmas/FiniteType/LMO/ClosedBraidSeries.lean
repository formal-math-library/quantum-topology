import Canon.Other.Proofs.FiniteType.LMO.Iota
import Canon.Other.Proofs.Lemmas.Braid.Closure.CrossingSumMoves
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Formula
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink

/-!
# The series of a closed braid

The glued series that the KZ associator gives to a word, with the inverse `ν` of the integral of
the hump once more than it has strands on each circle, and with a change of framing: the series
whose class under `ι_n` is the value of the closed braid with given framing numbers.

## Main definitions

* `Canon.FiniteType.humpInverse`: the inverse of the integral of the hump.
* `Canon.FiniteType.LMO.closedBraidSelfWrithe`: the self-writhe of a circle of a closed word.
* `Canon.FiniteType.LMO.closedBraidSeries`: the series of a closed word with framing numbers.
-/

noncomputable section

namespace Canon.FiniteType

open Kontsevich Kontsevich.ClosedBraid

/-- The inverse `ν` of the integral of the hump. -/
def humpInverse : UnframedCircleSeries ℂ :=
  SpatialFramedLink.exists_nu.choose_spec.choose

/-- Any inverse of the integral of the hump is `humpInverse`. -/
theorem eq_humpInverse {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (h : ν * UnframedCircleSeries.mk H = 1) :
    ν = humpInverse :=
  SpatialFramedLink.nu_unique hH h SpatialFramedLink.exists_nu.choose_spec.choose_spec.1
    SpatialFramedLink.exists_nu.choose_spec.choose_spec.2

namespace LMO

variable {n : ℕ} (w : BraidWord n)

/-- The circle of the closed word through a position. -/
def closedBraidCircle (p : Fin n) : Fin (ClosedBraid.numCircles w) :=
  (modelSystem w).componentEquiv (Quotient.mk _ p)

/-- Two positions lie on one circle exactly when they lie on one cycle of the permutation. -/
theorem closedBraidCircle_eq_iff (p q : Fin n) :
    closedBraidCircle w p = closedBraidCircle w q ↔
      (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q :=
  ((modelSystem w).componentEquiv.apply_eq_iff_eq.trans Quotient.eq).trans
    Equiv.Perm.sameCycle_inv

/-- A circle goes through the position at which it starts. -/
theorem closedBraidCircle_startPos (c : Fin (ClosedBraid.numCircles w)) :
    closedBraidCircle w (startPos w c) = c := by
  rw [closedBraidCircle, startPos, Quotient.out_eq]
  exact Equiv.apply_symm_apply _ c

/-- The signed number of crossings of a circle of a closed word with itself. -/
def closedBraidSelfWrithe (c : Fin (ClosedBraid.numCircles w)) : ℤ :=
  BraidWord.crossingLabelSum (fun x y => if x = c ∧ y = c then 1 else 0) w (closedBraidCircle w)

/-- The series of a closed word with the framing number `z c` on the circle `c`: the glued series
of the word with `ν` once more than the strands of each circle and the framing factor of the
difference to the self-writhe. -/
def closedBraidSeries (z : Fin (ClosedBraid.numCircles w) → ℤ) :
    ∀ m, FramedChordSpace ℂ (Skeleton.circles (ClosedBraid.numCircles w)) m :=
  (List.finRange (ClosedBraid.numCircles w)).foldr
    (fun c => CircleChordSeries.connectSumAt (.inl c)
      (humpInverse.deframe ^ (turns w c + 1) * framingFactor (z c - closedBraidSelfWrithe w c)))
    fun m => FramedChordSpace.glue (isGluing_closureGluing w)
      (ChordSeries.component ℂ (n + n) m (CupTree.braidValue kzAssociator w))

end LMO

end Canon.FiniteType
