import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic

/-!
# The reciprocal of the trihedral coefficient

The proof on fundamental shadow links weighs a triple of even colours by
`TuraevViro.ShadowLink.triInv`.  At the square of the variable `A` this is the reciprocal of the
official trihedral coefficient `TuraevViro.theta A` on admissible triples, and `0` on the others.

## Main results

* `Published3.Links.triInv_sq`
-/

open Canon.RobertsDouble

namespace Published3.Links

open scoped Classical in
/-- The weight of a triple of even colours is the reciprocal of the official trihedral coefficient
if the triple is admissible, and `0` otherwise. -/
theorem triInv_sq {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) (x : Fin 3 → Colour r) :
    TuraevViro.ShadowLink.triInv (A ^ 2) x =
      if TuraevViro.Admissible r (x 0).1 (x 1).1 (x 2).1 then
        (TuraevViro.theta A (x 0).1 (x 1).1 (x 2).1)⁻¹ else 0 := by
  rw [TuraevViro.ShadowLink.triInv, triangleInv, TuraevViro.theta_eq_other]
  refine if_congr (TuraevViro.admissible_iff_other hr _ _ _).symm (congrArg _ ?_) rfl
  exact (Canon.thetaCoefficient_comp_perm (A ^ 2) ![(x 0).1, (x 1).1, (x 2).1]
    (Equiv.swap 0 2)).symm

end Published3.Links
