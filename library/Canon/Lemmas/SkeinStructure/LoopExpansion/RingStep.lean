import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Kernel

/-!
# The pairing passes the strands

The pairing with struts at a colour passes the factors without legs at that colour.

## Main statements

* `SkeinStructure.LoopExpansion.strutPairing_mul_mul`: the pairing passes such factors.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {x : S}

omit [DecidableEq S] in
/-- The pairing with struts passes factors without legs at the colour on either side. -/
theorem strutPairing_mul_mul (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (n : ℕ) {a b : TangleSpace k κ} (ha : legFree κ x hx a = a) (hb : legFree κ x hx b = b)
    (f : TangleSpace k κ) :
    strutPairing κ x hx n (a * f * b) = a * strutPairing κ x hx n f * b := by
  rw [strutPairing_apply, strutPairing_apply, diffOp_mul_of_legFree_eq κ x hx _ _ hb,
    diffOp_mul_of_legFree_eq_left κ x hx _ ha, legFree_mul, legFree_mul, ha, hb]

end SkeinStructure.LoopExpansion

end
