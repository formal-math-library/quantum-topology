import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.UniversalArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.FormsModel

/-!
# Universal arrows from finitely generated cohomology of forms

Let `C` be a smooth algebra over an algebra `B` with coordinates, both smooth over a field of
characteristic zero.  A bounded complex of projective D-modules on `C` that corepresents forms has a
universal arrow to the inverse image from `B`, if forms with values in the transfer bimodule have
finitely generated cohomology over the differential operators of `B`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isUniversalArrowTo_of_finite_homology`
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands ComplexShape DerivedCategory DerivedGeometry Limits
open MulOpposite (op)
open SatakeTheory.CoarseFunctor.Fibres SatakeTheory.CoarseFunctor.Spencer
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] rightModule rightModule_smulCommClass rightModule_isHorizontalSMul

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  [CommRing C] [Algebra k C] [Algebra.Smooth k C] [Algebra B C] [IsScalarTower k B C]

/-- **Finitely generated cohomology gives a universal arrow** to the inverse image. -/
theorem exists_isUniversalArrowTo_of_finite_homology {n : ℕ} (cB : CoordinateSystem k B (Fin n))
    {G : Type u} [LieRing G] [Module k G] [Module.Finite k G] [LieRingModule G k]
    [LieRinehartRing k G] [LieRingModule G A] [IsFlatConnection k G A]
    {ρ : ConstantAction k A G (differentialOperators k C)} {E : Type u} [AddCommGroup E]
    [Module A E] [Module k E] [IsScalarTower k A E] [LieRingModule G E] [IsFlatConnection k G E]
    [IsEquivariantModule A G E] (Z : FormsModel ρ E)
    [∀ p, Module.Finite (differentialOperators k C) (Z.complex.X p)]
    [∀ p, Projective (Z.complex.X p)] {r : ℕ} (hr : ∀ p, r < p → IsZero (Z.complex.X p))
    (h : ∀ p, Module.Finite (differentialOperators k B)ᵐᵒᵖ
      ((formsComplex k (differentialOperators k B)ᵐᵒᵖ G
        (E ⊗[A] ρ.Representation (transferOperators k B C))).homology p)) :
    ∃ (N : DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
      (η : Q.obj (Z.complex.extend embeddingDownNat) ⟶
        (derivedPullback (IsScalarTower.toAlgHom k B C)).obj N),
      (derivedPullback (IsScalarTower.toAlgHom k B C)).IsUniversalArrowTo η := by
  obtain ⟨F, _, _, _, e, he, hF⟩ := exists_derivedInverseImage (k := k) B C
  obtain ⟨i⟩ := hF.isInverseImageAlong.nonempty_iso (isInverseImageAlong_derivedPullback _)
  have := cB.isNoetherianRing_differentialOperators.2
  have hR (M : Type u) [AddCommGroup M] [Module (differentialOperators k B)ᵐᵒᵖ M]
      [Module.Finite (differentialOperators k B)ᵐᵒᵖ M] :
      HasProjectiveDimensionLT (ModuleCat.of (differentialOperators k B)ᵐᵒᵖ M) (n + 2) := by
    have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    exact DifferentialFrame.hasProjectiveDimensionLT (Φ := cB.differentialFrame.transpose)
      (cB.differentialFrame.isCoordinate_transpose cB.isCoordinate_differentialFrame)
      (fun _ _ => inferInstance) (fun P _ => cB.height_add_ringKrullDim_quotient_mvPolynomial P) _
  obtain ⟨N, η, hη, -⟩ := exists_universalArrow_of_finite_homology F
    (T := ModuleCat.of _ (transferOperators k B C))
    (fun r => DifferentialFrame.transferAction (differentialOperators k C)
      (transferOperators k B C) (op r)) e he hR Z.complex hr (fun p => Z.forms p _)
    (fun p f => Z.forms_d p f) (fun p f r => Z.forms_comp p f _) h
  exact ⟨N, η ≫ i.hom.app N, (Functor.IsUniversalArrowTo.comp_iso_iff i η).2 hη⟩

end SatakeTheory.CoarseFunctor.Joint
