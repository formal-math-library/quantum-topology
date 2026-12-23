import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FlatDirectImage

/-!
# Direct images along an affine line

Let `B` be the ring of polynomials in one variable over a smooth algebra `S` over a field of
characteristic zero. The direct image of a complex of modules over the operators of `B` is the
complex itself, with the derivative along the variable as the differential; the operators of `S` act
on coefficients.

## Main results

* `DerivedGeometry.IsMonomialBasis.nonempty_directImage_shift_iso`: the direct image.
-/

universe u

noncomputable section

open BalancedTensorProduct CategoryTheory Limits
open SatakeTheory.CoarseFunctor.Joint

namespace DerivedGeometry.IsMonomialBasis

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S B : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B]

/-- The maps out of the transfer module are additive. -/
instance [Algebra S B] [IsScalarTower k S B] : (homFunctor (differentialOperators k B)
    (differentialOperators k S) (transferOperators k S B)).Additive :=
  (leftTensorAdjunction _ _ _).right_adjoint_additive

variable [CharZero k] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B}
  (hb : IsMonomialBasis b) {D : Derivation S B B} (hD : D (b 1) = 1)

/-- **The direct image along an affine line** is the complex of the derivative along the
variable. -/
theorem nonempty_directImage_shift_iso {f : S →ₐ[k] B} (hf : ∀ s, algebraMap S B s = f s) :
    Nonempty (directImage f ⋙ shiftFunctor _ (1 : ℤ) ≅
      DerivedCategory.coneDerived (hb.derivativeMap k hD)) := by
  have : Module.Free S B := .of_basis b
  obtain ⟨i⟩ := nonempty_directImage_iso_of_adjunction hf (inverseImageAdjunction k S B)
  obtain ⟨j⟩ := DerivedCategory.nonempty_kInjectiveDerived_shift_iso
    (hb.evaluation_comp_derivativeMap (k := k) hD) fun I _ => hb.shortExact_evaluation hD I
  exact ⟨Functor.isoWhiskerRight i _ ≪≫ j⟩

end DerivedGeometry.IsMonomialBasis

end
