import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Lemmas.Links3.QuantumGroup.CartanExponent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.HexagonEvaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Transport

/-!
# The exponent of the Cartan factor at values of the `H_i`

`Canon.FormalQuantumGroup.cartanValue` is the exponent of the Cartan factor at values of the `H_i`
under two actions, and `legExponent` is the exponent in two legs of a tensor power of the free
algebra.  Its coefficients are the official ones, and the official Cartan factor is the exponential
of its value at the `H_i ⊗ 1` and `1 ⊗ H_j`.

## Main results

* `Published3.Links.CartanExponent.drinfeldJimboCartan_eq`: the coefficients.
* `Published3.Links.CartanExponent.val_diagonalPart_eq`: the Cartan factor.
* `Published3.Links.CartanExponent.legExponent_eq`: two legs of a tensor power.
-/

open Canon.FormalQuantumGroup QuantumGroup
open Published3.Links.RootDatum (cartanDatum)

namespace Published3.Links.CartanExponent

variable {I : Type*} [Fintype I] [DecidableEq I] (D : Canon.CartanDatum I)
  {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The coefficients of `H_i ⊗ H_j` are the official ones. -/
theorem drinfeldJimboCartan_eq (i j : I) :
    drinfeldJimboCartan k D i j =
      algebraMap ℚ k (DrinfeldJimbo.cartanCoefficient (cartanDatum D) i j) := by
  rw [DrinfeldJimbo.cartanCoefficient_eq, drinfeldJimboCartan]
  simp [QuantumGroup.CartanDatum.pairing]

/-- **The Cartan factor** of the official `h`-adic quantum group at `q = e^{t h}` is the exponential
of `t h` times the exponent at the values `H_i ⊗ 1` and `1 ⊗ H_j`. -/
theorem val_diagonalPart_eq (t : PowerSeries k) (hC : (cartanDatum D).IsFiniteType) :
    (UhB.diagonalPart k (cartanDatum D) t hC).val =
      Hadic.exp k ((PowerSeries.X * t : PowerSeries k) • cartanValue (k := PowerSeries k) D
        (fun i => Hadic.tmul k (UhB.H k _ t i) 1) fun j => Hadic.tmul k 1 (UhB.H k _ t j)) := by
  simp only [DrinfeldJimbo.val_diagonalPart, cartanValue, drinfeldJimboCartan_eq,
    Hadic.tmul_mul_tmul, one_mul, mul_one]

/-- **The exponent in the legs `p` and `q`** of a tensor power is the exponent at the `H_i` in these
legs. -/
theorem legExponent_eq {n : ℕ} (p q : Fin n) : legExponent k D p q =
    cartanValue (k := k) D (fun i => inLeg p (freeH i)) fun j => inLeg q (freeH j) :=
  rfl

end Published3.Links.CartanExponent
