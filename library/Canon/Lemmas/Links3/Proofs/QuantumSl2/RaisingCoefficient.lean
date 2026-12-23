import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.DoubleBraiding
import Canon.Published3.QuantumSl2.Irreducible

/-!
# The raising coefficients of the irreducible modules

## Main results

* `Published3.Links.raiseCoeff_eq`: the coefficients in the proofs on torus knots are the entries of
  `E F` on the official irreducible module.
-/

namespace Published3.Links

open Canon.QHolonomicity

/-- **The raising coefficients.**  The coefficient `[i + 1] [n - i]` of the proofs for the module of
dimension `n + 1` is the coefficient of `v_i` in `E F v_i` in the official irreducible module
`V_n`, for `q = A²`. -/
theorem raiseCoeff_eq {K : Type*} [Field K] (A : Kˣ) {n : ℕ} (i : Fin n) :
    WeightModule.raiseCoeff A (n + 1) (i + 1) =
      (QuantumSl2.irreducibleModule (A ^ 2) n).E i.castSucc i.succ *
        (QuantumSl2.irreducibleModule (A ^ 2) n).F i.succ i.castSucc := by
  have hn (m : ℕ) : Canon.qNat (A ^ 2) m = QuantumGroup.qInt (A ^ 2) (m : ℤ) :=
    (QuantumGroup.qInt_natCast _ m).symm
  have hE : (QuantumSl2.irreducibleModule (A ^ 2) n).E i.castSucc i.succ =
      QuantumGroup.qInt (A ^ 2) ((n : ℤ) - (i : ℕ)) :=
    if_pos rfl
  have hF : (QuantumSl2.irreducibleModule (A ^ 2) n).F i.succ i.castSucc =
      QuantumGroup.qInt (A ^ 2) ((i : ℕ) + 1) :=
    if_pos rfl
  rw [hE, hF, mul_comm, WeightModule.raiseCoeff, hn, hn, Nat.add_sub_add_right,
    Nat.cast_sub i.isLt.le, Nat.cast_succ]

end Published3.Links
