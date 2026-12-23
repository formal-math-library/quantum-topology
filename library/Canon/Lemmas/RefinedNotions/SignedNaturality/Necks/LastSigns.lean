/-
The signs of ends whose last angle is added to the others.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.CornerSigns

/-!
# The sign of the last angle

The sign of an end with several angles is that of the corner of the other angles when the last one
is added to it.

## Main definitions

* `RefinedNotions.SignedNaturality.lastSign`: the sign.
-/

open RefinedNotions.SignedNecks
open Supplements.ContactIndependence (withAngle)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The sign of an end with the angles `θ`: the sign of the corner of the other angles when the last
one is added to it. -/
def lastSign {n : ℕ} (θ : Fin n → ℝ) : ℤˣ :=
  if h : 2 ≤ n then
    haveI : NeZero (n - 1) := ⟨by omega⟩
    cornerSign (n - 1) (θ ⟨n - 1, by omega⟩) fun k => θ ⟨k, by omega⟩
  else 1

/-- The sign of an end with one angle added. -/
theorem lastSign_withAngle {d : ℕ} [hd : NeZero d] (p : ℝ) (a : Fin d → ℝ) :
    lastSign (withAngle p a) = cornerSign d p a := by
  refine (dif_pos (Nat.succ_le_succ (Nat.pos_of_ne_zero hd.out))).trans ?_
  exact congrArg₂ (cornerSign d) (Fin.snoc_last _ _)
    (funext fun k => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ k)

end RefinedNotions.SignedNaturality
