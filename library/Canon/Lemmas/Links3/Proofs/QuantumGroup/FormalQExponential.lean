/-
The coefficients of the two q-exponential series over power series.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.QuasiRMatrix
import Canon.Published3.QuantumGroup.QExponentialSeries

/-!
# The q-exponentials of the formal quantum group

The factors of the R-matrix of the formal quantum group are `q`-exponentials whose base is a power
series in `ℏ`.  The proofs name the coefficients of the two series `e_p(x)` and `E_p(-x)`, which are
inverse to each other.

## Main results

* `Published3.Links.FormalQExponential.qExpCoeff_eq`: the coefficients of `e_p(x)`.
* `Published3.Links.FormalQExponential.qExpInvCoeff_eq`: the coefficients of `E_p(-x)`.
-/

namespace Published3.Links.FormalQExponential

open PowerSeries Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] (p : k⟦X⟧) (m : ℕ)

/-- The coefficients of the `q`-exponential are those of the series `e_p(x)`. -/
theorem qExpCoeff_eq : qExpCoeff p m = coeff m (qExpSeries p) :=
  (coeff_mk _ _).symm

/-- The coefficients of the inverse of the `q`-exponential are those of the series `E_p(-x)`. -/
theorem qExpInvCoeff_eq : qExpInvCoeff p m = coeff m (rescale (-1) (secondQExpSeries p)) := by
  rw [coeff_rescale, secondQExpSeries, coeff_mk, qExpInvCoeff, qExpCoeff_eq, mul_assoc]

end Published3.Links.FormalQExponential
