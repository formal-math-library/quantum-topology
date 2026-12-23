/-
The multiples of the ordered monomials of a quantum group by q-Pochhammer symbols.
-/
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.HalfProducts
import Canon.Published3.QuantumGroup.DilatedPBW

/-!
# The elements `(q; q)_n E^(n)` and `(q; q)_n F^(n)`: two versions that agree

The proofs multiply the ordered monomials `E^(n)` and `F^(n)` over `ℚ(q)` by a product of
q-Pochhammer symbols that they compute in `ℤ[q, q⁻¹]`.  The isomorphism of the two quantum groups of
the root lattice carries the official elements to those of the proofs.

## Main results

* `Published3.Links.DilatedPBW.genericEquiv_dilatedPosMonomial`
* `Published3.Links.DilatedPBW.genericEquiv_dilatedNegMonomial`
-/

namespace Published3.Links.DilatedPBW

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The factor of the proofs is the official product of q-Pochhammer symbols. -/
theorem integralLaurentHom_halfScale (w : List I) (n : Fin w.length → ℕ) :
    Canon.integralLaurentHom (Canon.NegativeHalf.halfScale C.toOther n) =
      ∏ r, qPochhammerSelf (((genericParameter ℚ ^ C.d (w.get r)) ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        (n r) := by
  rw [Canon.NegativeHalf.halfScale, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Canon.map_qPochhammer, qPochhammer_eq_qPochhammerSelf, Canon.integralLaurentHom_T,
    ← pow_mul, mul_comm]
  rfl

variable [DecidableEq I]

/-- **The elements `(q; q)_n E^(n)`.** The isomorphism of the two quantum groups over `ℚ(q)` carries
the official element to that of the proofs. -/
theorem genericEquiv_dilatedPosMonomial (w : List I) (n : Fin w.length → ℕ) :
    Uq.genericEquiv C (PBW.dilatedPosMonomial (RatFunc ℚ) (genericParameter ℚ) C w n) =
      Canon.QuantumGroup.pbwScaledE C.toOther n := by
  rw [PBW.dilatedPosMonomial, map_smul, Canon.QuantumGroup.pbwScaledE, integralLaurentHom_halfScale]
  exact congrArg _ (RootVector.otherEquiv_posDividedMonomial C (genericParameter ℚ) w n)

/-- **The elements `(q; q)_n F^(n)`.** The isomorphism of the two quantum groups over `ℚ(q)` carries
the official element to that of the proofs. -/
theorem genericEquiv_dilatedNegMonomial (w : List I) (n : Fin w.length → ℕ) :
    Uq.genericEquiv C (PBW.dilatedNegMonomial (RatFunc ℚ) (genericParameter ℚ) C w n) =
      Canon.QuantumGroup.pbwScaledF C.toOther n := by
  rw [PBW.dilatedNegMonomial, map_smul, Canon.QuantumGroup.pbwScaledF, integralLaurentHom_halfScale]
  exact congrArg _ (RootVector.otherEquiv_negDividedMonomial C (genericParameter ℚ) w n)

end Published3.Links.DilatedPBW
