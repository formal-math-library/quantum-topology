/-
The integral closure of an affine domain is finite.
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The integral closure of an affine domain is finite

## Main results

* `Supplements.finite_integralClosure`: a domain that is finitely generated over a field of
  characteristic zero has a finite integral closure in its field of fractions.
-/

namespace Supplements

attribute [local instance] FractionRing.liftAlgebra in
/-- The integral closure of an affine domain in its field of fractions is a finite module. -/
theorem finite_integralClosure (k A : Type*) [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin d) k) A := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin d) k) A := hfin
  have : FaithfulSMul (MvPolynomial (Fin d) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have : IsIntegralClosure (integralClosure A (FractionRing A)) (MvPolynomial (Fin d) k)
      (FractionRing A) :=
    { algebraMap_injective := Subtype.val_injective
      isIntegral_iff {x} := ⟨fun h => ⟨⟨x, h.tower_top⟩, rfl⟩, fun ⟨y, hy⟩ =>
        hy ▸ isIntegral_trans _ y.2⟩ }
  have := IsIntegralClosure.finite (MvPolynomial (Fin d) k)
    (FractionRing (MvPolynomial (Fin d) k)) (FractionRing A) (integralClosure A (FractionRing A))
  exact Module.Finite.of_restrictScalars_finite (MvPolynomial (Fin d) k) A _

end Supplements
