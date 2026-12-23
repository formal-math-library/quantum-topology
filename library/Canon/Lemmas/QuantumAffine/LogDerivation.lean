import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-!
# Derivations of monoid algebras given on monomials

An additive map `L` from exponents to the monoid algebra gives the derivation
`m ↦ m · L m`; the screening operators are of this kind.
-/

open AddMonoidAlgebra

namespace QuantumAffine

variable {R M : Type*} [CommRing R] [AddCommGroup M]

/-- The linear map sending the monomial of exponent `m` to itself times `L m`. -/
noncomputable def logDerivativeMap (L : M →+ AddMonoidAlgebra R M) :
    AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M :=
  (Finsupp.linearCombination R fun m => single m (1 : R) * L m) ∘ₗ
    (coeffLinearEquiv R).toLinearMap

/-- The value of `logDerivativeMap` on a monomial. -/
theorem logDerivativeMap_single (L : M →+ AddMonoidAlgebra R M) (m : M) (r : R) :
    logDerivativeMap L (single m r) = single m r * L m := by
  rw [logDerivativeMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change Finsupp.linearCombination R _ (single m r).coeff = _
  rw [coeff_single, Finsupp.linearCombination_single, ← smul_mul_assoc,
    smul_single, smul_eq_mul, mul_one]

/-- The derivation of a monoid algebra with logarithmic derivative `L` on monomials. -/
noncomputable def logDerivation (L : M →+ AddMonoidAlgebra R M) :
    Derivation R (AddMonoidAlgebra R M) (AddMonoidAlgebra R M) :=
  Derivation.mk' (logDerivativeMap L) fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul, map_add, hx, hy, map_add]
      simp only [smul_eq_mul]
      ring
    | single m r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [mul_add, map_add, hx, hy, map_add]
        simp only [smul_eq_mul]
        ring
      | single n s =>
        rw [single_mul_single, logDerivativeMap_single, logDerivativeMap_single,
          logDerivativeMap_single, map_add, smul_eq_mul, smul_eq_mul, ← single_mul_single]
        ring

/-- The value of `logDerivation` on a monomial. -/
@[simp]
theorem logDerivation_single (L : M →+ AddMonoidAlgebra R M) (m : M) (r : R) :
    logDerivation L (single m r) = single m r * L m :=
  logDerivativeMap_single L m r

end QuantumAffine
