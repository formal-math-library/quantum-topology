import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The anti-involution of a quantum torus that inverts the parameter

For an alternating form `ω` and a ring endomorphism `σ` of the scalars with `σ q = q⁻¹`, the
quantum torus of `ω` has an antihomomorphism that fixes the generators `e a` and is semilinear
over `σ`: the relations `e a * e b = q ^ ω a b • e (a + b)` are carried to
`e b * e a = q ^ (-ω a b) • e (a + b)`, which hold since `ω b a = -ω a b`. When `σ` is injective
it extends to the skew field of fractions. For an involution `σ` this is the anti-involution
`∗` of Fock and Goncharov.

The construction goes through the opposite of the skew field of fractions with the scalars
acting through `σ`, an algebra over the scalars to which the universal properties of the
quantum torus and of its skew field of fractions apply.

## Main definitions

* `Skein.QuantumTorus.FractionField.SemilinearOp σ q ω`: the opposite of the skew field of
  fractions, with the scalars acting through `σ`.
* `Skein.QuantumTorus.FractionField.antiHom σ hσi hσ hω`: the antihomomorphism of the skew field
  of fractions, as a ring homomorphism into the opposite ring, with its values
  `antiHom_toFractionField_e` on the generators and its semilinearity `antiHom_smul`.
-/

namespace Skein

namespace QuantumTorus

open MulOpposite

section

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- An alternating form is antisymmetric. -/
theorem form_swap (hω : ∀ x, ω x x = 0) (a b : Λ) : ω b a = -ω a b := by
  have h := hω (a + b)
  simp only [map_add, AddMonoidHom.add_apply, hω, zero_add, add_zero] at h
  omega

/-- A ring endomorphism of the scalars that sends `q` to `q⁻¹` sends `q ^ n` to `q ^ (-n)`. -/
theorem map_val_zpow (σ : R →+* R) (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (n : ℤ) :
    σ ((q ^ n : Rˣ) : R) = ((q ^ (-n) : Rˣ) : R) := by
  have h : Units.map (σ : R →* R) q = q⁻¹ := Units.ext hσ
  have h2 : Units.map (σ : R →* R) (q ^ n) = q ^ (-n) := by
    rw [map_zpow, h, inv_zpow, zpow_neg]
  exact congrArg Units.val h2

end

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

namespace FractionField

/-- The opposite of the skew field of fractions of a quantum torus, with the scalars acting
through the ring endomorphism `σ`. -/
def SemilinearOp (_σ : R →+* R) (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : Type _ :=
  (FractionField R q ω)ᵐᵒᵖ

namespace SemilinearOp

variable (σ : R →+* R)

/-- The skew field structure is that of the opposite of the skew field of fractions. -/
noncomputable instance : DivisionRing (SemilinearOp σ q ω) :=
  MulOpposite.instDivisionRing

/-- The algebra structure in which a scalar `r` acts as `σ r`. -/
noncomputable instance : Algebra R (SemilinearOp σ q ω) :=
  ((algebraMap R (FractionField R q ω)ᵐᵒᵖ).comp σ).toAlgebra' fun c x =>
    Algebra.commutes (σ c) x

/-- The identification with the opposite of the skew field of fractions. -/
noncomputable def toOp : SemilinearOp σ q ω ≃+* (FractionField R q ω)ᵐᵒᵖ :=
  RingEquiv.refl _

/-- The scalars act through `σ`. -/
theorem toOp_smul (r : R) (x : SemilinearOp σ q ω) : toOp σ (r • x) = σ r • toOp σ x := by
  change algebraMap R (FractionField R q ω)ᵐᵒᵖ (σ r) * toOp σ x = σ r • toOp σ x
  rw [Algebra.smul_def]

end SemilinearOp

open SemilinearOp

/-- The antihomomorphism on the quantum torus that fixes the generators and is semilinear over
`σ`, as an algebra homomorphism into the opposite of the skew field of fractions with the
scalars acting through `σ`. -/
noncomputable def antiHomTorus (σ : R →+* R) (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R))
    (hω : ∀ x, ω x x = 0) : QuantumTorus R q ω →ₐ[R] SemilinearOp σ q ω :=
  QuantumTorus.lift (fun a => (toOp σ).symm (op (toFractionField q ω (e q ω a))))
    (fun a b => by
      apply (toOp σ).injective
      rw [map_mul, toOp_smul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply, map_val_zpow σ hσ, ← op_mul, ← map_mul, e_mul_e, map_smul,
        op_smul, form_swap hω, add_comm])
    (by
      apply (toOp σ).injective
      rw [RingEquiv.apply_symm_apply, e_zero, map_one, op_one, map_one])

/-- The antihomomorphism fixes the generators. -/
theorem antiHomTorus_e (σ : R →+* R) (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R))
    (hω : ∀ x, ω x x = 0) (a : Λ) :
    toOp σ (antiHomTorus σ hσ hω (e q ω a)) = op (toFractionField q ω (e q ω a)) := by
  rw [antiHomTorus, lift_e, RingEquiv.apply_symm_apply]

/-- For an injective `σ` the antihomomorphism on the quantum torus is injective. -/
theorem antiHomTorus_injective (σ : R →+* R) (hσi : Function.Injective σ)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (hω : ∀ x, ω x x = 0) :
    Function.Injective (antiHomTorus (ω := ω) σ hσ hω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  set c := (basis q ω).repr x with hc
  have hx' : x = ∑ a ∈ c.support, c a • e q ω a := by
    conv_lhs => rw [← (basis q ω).linearCombination_repr x]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, basis_apply, hc]
  have h1 : toOp σ (antiHomTorus σ hσ hω x) =
      op (toFractionField q ω (∑ a ∈ c.support, σ (c a) • e q ω a)) := by
    conv_lhs => rw [hx']
    rw [map_sum, map_sum, map_sum, Finset.op_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, toOp_smul, antiHomTorus_e, map_smul, op_smul]
  rw [hx, map_zero] at h1
  have h2 : ∑ a ∈ c.support, σ (c a) • e q ω a = 0 := by
    have := (op_eq_zero_iff _).1 h1.symm
    exact (map_eq_zero_iff _ toFractionField_injective).1 this
  have h3 : c = 0 := by
    ext a
    by_cases ha : a ∈ c.support
    · have := linearIndependent_iff'.1 (linearIndependent_e (q := q) (ω := ω)) c.support
        (fun a => σ (c a)) h2 a ha
      exact hσi (this.trans (map_zero σ).symm)
    · exact Finsupp.notMem_support_iff.1 ha
  exact (basis q ω).repr.map_eq_zero_iff.1 h3

/-- The antihomomorphism of the skew field of fractions of the quantum torus of an alternating
form that fixes the generators and is semilinear over an injective ring endomorphism `σ` of the
scalars with `σ q = q⁻¹`, as a ring homomorphism into the opposite ring. -/
noncomputable def antiHom (σ : R →+* R) (hσi : Function.Injective σ)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (hω : ∀ x, ω x x = 0) :
    FractionField R q ω →+* (FractionField R q ω)ᵐᵒᵖ :=
  (toOp (q := q) (ω := ω) σ).toRingHom.comp
    (lift (antiHomTorus σ hσ hω) (antiHomTorus_injective σ hσi hσ hω)).toRingHom

/-- The antihomomorphism fixes the generators of the skew field of fractions. -/
theorem antiHom_toFractionField_e (σ : R →+* R) (hσi : Function.Injective σ)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (hω : ∀ x, ω x x = 0) (a : Λ) :
    antiHom σ hσi hσ hω (toFractionField q ω (e q ω a)) =
      op (toFractionField q ω (e q ω a)) := by
  change toOp σ (lift (antiHomTorus σ hσ hω) (antiHomTorus_injective σ hσi hσ hω)
    (toFractionField q ω (e q ω a))) = _
  rw [lift_toFractionField, antiHomTorus_e]

/-- The antihomomorphism is semilinear over `σ`. -/
theorem antiHom_smul (σ : R →+* R) (hσi : Function.Injective σ)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (hω : ∀ x, ω x x = 0) (r : R)
    (x : FractionField R q ω) :
    antiHom σ hσi hσ hω (r • x) = σ r • antiHom σ hσi hσ hω x := by
  change toOp σ (lift (antiHomTorus σ hσ hω) (antiHomTorus_injective σ hσi hσ hω)
    (r • x)) = _
  rw [map_smul, toOp_smul]
  rfl

end FractionField

end QuantumTorus

end Skein
