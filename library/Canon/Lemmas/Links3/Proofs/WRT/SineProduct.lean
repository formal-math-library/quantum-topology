import Canon.Published3.QuantumGroup.SineFactorial
import Canon.QuantumGroup.CurlyFactorial
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The quantum factorial in the proof on surgeries along the figure-eight knot

The proof on the growth of the invariants of the surgeries along the figure-eight knot works with
the product of the numbers `2 sin (2πj/r)`. It is the quantum factorial `{a}!` at the root of unity
`e^{2πi/r}`, up to a power of `i`.

## Main results

* `Published3.Links.SineProduct.sineProduct_eq`: the product is the real form of the factorial.
* `Published3.Links.SineProduct.curlyFactorial_eq`: the factorial itself is `i ^ a` times the
  product.
-/

open WRT.FigureEightAsymptotics

namespace Published3.Links.SineProduct

/-- **The product is the quantum factorial in its real form**, for all `r` and `a`. -/
theorem sineProduct_eq (r a : ℕ) : sineProduct r a = sineFactorial r a := by
  induction a with
  | zero => simp [sineProduct, sineFactorial]
  | succ a ih =>
    have h : sineFactorial r (a + 1) =
        sineFactorial r a * (2 * Real.sin (2 * Real.pi * (a + 1 : ℕ) / r)) :=
      Finset.prod_Icc_succ_top (by omega) _
    rw [h, ← ih, Nat.cast_add_one]
    exact Finset.prod_range_succ _ _

/-- **The quantum factorial `{a}!` is `i ^ a` times the product**, for all `r` and `a`. -/
theorem curlyFactorial_eq (r a : ℕ) :
    QuantumGroup.curlyFactorial r a = Complex.I ^ a * (sineProduct r a : ℂ) := by
  induction a with
  | zero => simp [QuantumGroup.curlyFactorial, sineProduct]
  | succ a ih =>
    have h₁ : QuantumGroup.curlyFactorial r (a + 1) = QuantumGroup.curlyFactorial r a *
        (Complex.exp (2 * Real.pi * Complex.I / r) ^ (a + 1) -
          (Complex.exp (2 * Real.pi * Complex.I / r) ^ (a + 1))⁻¹) :=
      Finset.prod_Icc_succ_top (by omega) _
    have h₂ : sineProduct r (a + 1) =
        sineProduct r a * (2 * Real.sin (2 * Real.pi * (a + 1) / r)) := Finset.prod_range_succ _ _
    have h₃ : ((a + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / r) =
        2 * Real.pi * (a + 1) / r * Complex.I := by
      push_cast
      ring
    have h₄ := Complex.two_sin (2 * Real.pi * (a + 1) / r)
    rw [h₁, h₂, ih, ← Complex.exp_nat_mul, ← Complex.exp_neg, h₃, ← neg_mul]
    push_cast
    rw [h₄]
    linear_combination (-Complex.I ^ a * (sineProduct r a : ℂ) *
      (Complex.exp (-(2 * Real.pi * (a + 1) / r) * Complex.I) -
        Complex.exp (2 * Real.pi * (a + 1) / r * Complex.I))) * Complex.I_mul_I

end Published3.Links.SineProduct
