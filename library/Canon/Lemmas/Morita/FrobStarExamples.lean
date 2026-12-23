/-
The rational numbers as objects of `Frob*`, with a twisted identity 1-morphism.
-/
import Mathlib.Algebra.Algebra.Rat
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.StellarExamples
import Canon.Lemmas.Morita.TwistedComposite
import Canon.Morita.FrobStar
import Canon.Morita.StellarComp

/-!
# Rational examples in `Frob*`

* `Morita.FrobStar.Examples.rat`, `Morita.FrobStar.Examples.ratTwo`: the rational numbers with
  the stellar structure of the identity and the Frobenius forms `x ↦ x`, `x ↦ 2 * x`.
* `Morita.FrobStar.Examples.negId`: the identity Morita context of the rational numbers with
  the negative of the canonical isomorphism.
-/

open CategoryTheory

open scoped TensorProduct

namespace Morita.FrobStar.Examples

/-- The rational numbers with the stellar structure of the identity, the Frobenius form
`x ↦ x` and the Frobenius element `1 ⊗ 1`. -/
def rat : FrobStar ℚ where
  A := Alg2.of ℚ ℚ
  stellar := Stellar.unit ℚ
  e := (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  form := ((1 : ℚˣ) : ℚ) • LinearMap.id
  separable := Frobenius.isSeparableAlgebra_groundRing ℚ
  frobenius := Frobenius.isSymmetricFrobeniusTriple_groundRing 1
  compatible := fun (n : ℚ) (m : ℚ) => by
    rw [Stellar.unit_σ_hom_g_apply, Stellar.unit_σ_hom_f_apply]

/-- The rational numbers with the stellar structure of the identity, the Frobenius form
`x ↦ 2 * x` and the Frobenius element `(1 / 2) • (1 ⊗ 1)`. -/
def ratTwo : FrobStar ℚ where
  A := Alg2.of ℚ ℚ
  stellar := Stellar.unit ℚ
  e := (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  form := ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) • LinearMap.id
  separable := Frobenius.isSeparableAlgebra_groundRing ℚ
  frobenius := Frobenius.isSymmetricFrobeniusTriple_groundRing (Units.mk0 (2 : ℚ) two_ne_zero)
  compatible := fun (n : ℚ) (m : ℚ) => by
    rw [Stellar.unit_σ_hom_g_apply, Stellar.unit_σ_hom_f_apply]

/-- The 1-morphism of `Frob*` from the rational numbers to themselves made of the identity
Morita context and the negative of the canonical isomorphism. -/
noncomputable def negId : FrobStar.Hom rat rat :=
  { (Stellar.Hom.id rat.stellar).twist (-1) with
    compatible := Context.isCompatible_refl rat.frobenius.symmetric }

end Morita.FrobStar.Examples
