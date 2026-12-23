/-
The Gauss sums and the central charge of the quotient of the tilting modules of quantum `sl₂` by
the negligible morphisms.
-/
import Canon.Lemmas.QuantumSl2.GaussSum
import Canon.Lemmas.QuantumSl2.TiltingRibbon

/-!
# The Gauss sums of the quotient of the tilting modules

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ ≥ 2`.  Forgetting the divided powers
is a ribbon equivalence from the quotient of the tilting modules of quantum `sl₂` by the
negligible morphisms to the quotient category `QuantumSl2.FundamentalQuotient s`, so the two
categories have the same Gauss sums and the same central charge, for every choice of duals.  This
file contains lemmas only.

* `QuantumSl2.VerlindeCat.gaussSum_twist`: the Gauss sums are
  `τ^± = ∑ s ^ (± n (n + 2)) [n + 1]_q ^ 2`.
* `QuantumSl2.VerlindeCat.centralCharge_twist_of_eq_exp`: for `s = exp(2πi a/16)` with `a` odd
  the central charge is `exp(2πi 3a/16)`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat QuantumGroup

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the Gauss sums of the
quotient of the tilting modules for its twist are the sums
`τ^± = ∑ s ^ (± n (n + 2)) [n + 1]_q ^ 2` over `n = 0, …, ℓ - 2`, for every choice of duals. -/
theorem gaussSum_twist {s : kˣ} {ℓ : ℕ} [RightRigidCategory (VerlindeCat s)] (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) (ε : ℤˣ) :
    gaussSum k (twist s) ε =
      ∑ i ∈ Finset.range (ℓ - 1),
        ((s : k) ^ (i * (i + 2))) ^ (ε : ℤ) * qInt (s ^ 2) ((i : ℤ) + 1) ^ 2 :=
  ((isRibbonEquivalent hℓ hs).gaussSum_eq ε).trans (FundamentalQuotient.gaussSum_twist hℓ hs ε)

/-- For `s = exp(2πi a/16)` with `a` odd, so that `q ^ 2 = s ^ 4` is a primitive fourth root of
unity, the multiplicative central charge of the quotient of the tilting modules is
`s ^ 3 = exp(2πi 3a/16)`, for every choice of duals. -/
theorem centralCharge_twist_of_eq_exp {s : ℂˣ} [RightRigidCategory (VerlindeCat s)] {a : ℕ}
    (ha : Odd a) (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I * a / 16)) :
    centralCharge (RingHom.id ℂ) (twist s) =
      Complex.exp (2 * Real.pi * Complex.I * (3 * a) / 16) :=
  (isRibbonEquivalent (by norm_num)
    (FundamentalQuotient.isPrimitiveRoot_pow_four_of_eq_exp ha hs)).centralCharge_eq.trans
    (FundamentalQuotient.centralCharge_twist_of_eq_exp ha hs)

end VerlindeCat

end QuantumSl2
