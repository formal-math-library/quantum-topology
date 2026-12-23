/-
The operators of the proofs on the functions on `ℤ/M` are the official Weyl and Weil operators.
-/
import Canon.Lemmas.EichlerIntegral.WeilOperators
import Canon.Published3.NumberTheory.WeilRepresentation

/-!
# The Weil representation on the functions on `ℤ/M`

The proofs on Eichler integrals have their own operators for the Heisenberg group, for the
translations and for the inversion.  They are equal to the official ones.

## Main results

* `Published3.Links.WeilRepresentation.weyl_eq`: the Weyl operators are equal.
* `Published3.Links.WeilRepresentation.shiftOp_eq`: the operators of the translations are equal.
* `Published3.Links.WeilRepresentation.fourierOp_eq`: the operators of the inversion are equal.
-/

namespace Published3.Links.WeilRepresentation

variable (M : ℕ) [NeZero M]

/-- **The Weyl operators** are equal. -/
theorem weyl_eq (a b : ℤ) : EichlerIntegral.weyl M a b = weylOperator M a b := by
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [EichlerIntegral.weyl_apply, ← mul_assoc]
  rfl

/-- **The operators of the translations** in the Weil representation are equal. -/
theorem shiftOp_eq (n : ℤ) : EichlerIntegral.shiftOp M n = weilTranslation M n := by
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [EichlerIntegral.shiftOp_apply]
  refine congrArg (fun c => Complex.exp c * f x) ?_
  ring

/-- **The operators of the inversion** in the Weil representation are equal. -/
theorem fourierOp_eq : EichlerIntegral.fourierOp M = weilInversion M := by
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [EichlerIntegral.fourierOp_apply, Pi.smul_apply, smul_eq_mul, EichlerIntegral.finFourier,
    ← mul_assoc, mul_comm (Real.pi / 4 : ℂ), ← div_eq_mul_inv]
  refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun y _ => ?_)
  · rw [← mul_div_assoc, mul_comm Complex.I]
  · rw [mul_comm, mul_comm y x]

end Published3.Links.WeilRepresentation
