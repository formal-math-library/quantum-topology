import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Contraction.Reflection
import Canon.Lemmas.MainEquivalence.Contraction.TransferModule

/-!
# Direct images of contracted complexes

Let the variables of an algebra of polynomials over a smooth algebra `S` have positive weights. The
direct image to `S` of a complex with integral spectrum vanishes if there are no arrows from it to
complexes on which the variables are locally nilpotent.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_directImage`
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory DerivedGeometry Limits MvPolynomial

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S B : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] [Algebra S B] [IsScalarTower k S B]

variable (k S B) in
/-- The derived inverse image of the operators is the transfer module. -/
theorem nonempty_derivedPullback_freeObject_iso :
    Nonempty ((derivedPullback (IsScalarTower.toAlgHom k S B)).obj
      (freeObject (differentialOperators k S)) ≅ transferObject k S B) := by
  obtain ⟨G, _, _, _, e, -, hG⟩ := exists_derivedInverseImage (k := k) S B
  obtain ⟨i⟩ := (isInverseImageAlong_derivedPullback (IsScalarTower.toAlgHom k S B)).nonempty_iso
    hG.isInverseImageAlong
  exact ⟨i.app _ ≪≫ e⟩

/-- A direct image vanishes if there are no arrows from the translates of the transfer module. -/
theorem isZero_directImage_of_forall_eq_zero
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (h : ∀ (j : ℤ) (f : (transferObject k S B)⟦j⟧ ⟶ X), f = 0) :
    IsZero ((directImage (IsScalarTower.toAlgHom k S B)).obj X) := by
  obtain ⟨i⟩ := nonempty_derivedPullback_freeObject_iso k S B
  refine isZero_of_free_shift fun n f =>
    ((directImageAdjunction (IsScalarTower.toAlgHom k S B)).homEquiv _ _).symm.injective ?_
  have hz (g : (derivedPullback (IsScalarTower.toAlgHom k S B)).obj
      ((freeObject (differentialOperators k S))⟦n⟧) ⟶ X) : g = 0 :=
    ((Iso.inv_comp_eq (((derivedPullback (IsScalarTower.toAlgHom k S B)).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso i)).mp (h n _)).trans comp_zero
  exact (hz _).trans (hz _).symm

variable [CharZero k] {m n : ℕ} (c : CoordinateSystem k S (Fin m))
  (e : MvPolynomial (Fin n) S ≃ₐ[S] B) {w : Fin n → ℕ} (hw : ∀ j, 0 < w j)

/-- **Direct images of contracted complexes** vanish if there are no arrows to torsion complexes. -/
theorem isZero_directImage {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hX : integralSpectrum (c.positiveCoordinates e w hw).euler X)
    (hXZ : ∀ Z : DerivedCategory (ModuleCat.{u} (differentialOperators k B)),
      (∀ j, powerTorsion (mulOperator (e (MvPolynomial.X j)) : differentialOperators k B) Z) →
        ∀ f : X ⟶ Z, f = 0) :
    IsZero ((directImage (IsScalarTower.toAlgHom k S B)).obj X) := by
  refine isZero_directImage_of_forall_eq_zero fun j f => ?_
  exact (cancel_epi ((shiftFunctor _ j).map ((singleFunctor _ 0).map
    (c.constantModuleIso e).hom))).1 (((c.positiveCoordinates e w hw).eq_zero_of_integralSpectrum
      k hX hXZ j _).trans comp_zero.symm)

end SatakeTheory.CoarseFunctor.Joint

end
