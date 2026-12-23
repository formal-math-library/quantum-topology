import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRibbonScalar
import Canon.Published3.QuantumGroup.RibbonExponent

/-!
# The exponent of the ribbon element at a weight

The polynomial `Canon.CartanDatum.ribbonExponent` of a Cartan datum of finite type and a longest
word has the value `-(l, l + 2ρ) / 2` at every weight `l`, which is the official exponent.

## Main results

* `eval_ribbonExponent`: the values of the polynomial.
-/

namespace Published3.Links.RibbonExponent

open _root_.QuantumGroup

/-- **The exponent of the ribbon element.**  The values of the polynomial at the weights are the
official exponents. -/
theorem eval_ribbonExponent {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) (l : I → ℤ) :
    MvPolynomial.eval (fun i => (l i : ℚ)) (C.toOther.ribbonExponent w) =
      Published3.QuantumGroup.ribbonExponent C l := by
  rw [FormalRibbonScalar.eval_ribbonExponent hC hw, Published3.QuantumGroup.ribbonExponent,
    neg_div, div_eq_mul_inv]

end Published3.Links.RibbonExponent
