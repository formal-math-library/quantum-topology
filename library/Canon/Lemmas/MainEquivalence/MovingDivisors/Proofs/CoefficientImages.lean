import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ImageComplexes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SectionCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ShiftedExponentials

/-!
# Coefficients are direct images

Let `c` be a smooth point of a prestack `Y` over an algebra `B`, let `b` be a map from the spectrum
of `B` to the spectrum of `S`, and let `ψ` be a function on the spectrum of `B`.  The coefficient of
a sheaf on `Y` along `c` and `ψ` is the complex of a sheaf on the spectrum of `S`, the direct image
of the product of the exponential of `ψ` with the inverse image of the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDirectImage_colourCoefficient`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open LanglandsStatement (IsExponentialCrystal)
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)

namespace SatakeTheory.MainEquivalence

/-- **Coefficients are direct images**, up to shifts. -/
theorem exists_isDirectImage_colourCoefficient {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {e : (DerivedGeometry.Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {Y : ClassicalPrestack k} (c : Y.obj) [Algebra.Smooth k (Y.p.obj c)]
    {b : (affineBase (Y.p.obj c)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (ψ : Y.p.obj c) (n : ℤ) (Φ : sheafColours Y.deRham) :
    ∃ K : sheafColours (affineBase S).deRham,
      Nonempty ((colourComplex (basePoint S)).obj K ≅
        ((colourCoefficient c (affineMap b) ψ).obj Φ)⟦n⟧) ∧
      ∃ γ : (colourPullback (deRhamMap b)).obj K ⟶
          shiftedExponential e ψ n ⊗ (colourPullback (deRhamMap (pointsTo c))).obj Φ,
        IsDirectImage (deRhamMap b) γ := by
  obtain ⟨m, hm⟩ := exists_hom_basePoint b (basePoint (Y.p.obj c))
  obtain ⟨T, ⟨hT⟩, ⟨i₁⟩⟩ := exists_rightAdjoint_of_universal (nonempty_unique_hom _)
    (nonempty_unique_hom S) m (affineMap b) (hφ := hm)
  let Φ' := (colourPullback (deRhamMap (pointsTo c))).obj Φ
  obtain ⟨i₂⟩ := nonempty_tensorLeft_shiftedExponential_iso ψ n he
  obtain ⟨i₃⟩ := nonempty_pointsTo_colourComplex_iso (𝟙 c)
    (β := BasedFunctor.id (affineBase (Y.p.obj c)).toBasedCategory) (Y.p.map_id c).symm
  refine ⟨T.obj (shiftedExponential e ψ n ⊗ Φ'), ⟨i₁.app _ ≪≫ (directImage _).mapIso ?_ ≪≫
    ((directImage (affineMap b).hom).commShiftIso n).app _⟩, _, isDirectImage_counit hT _⟩
  exact i₂.app Φ' ≪≫ (exponentialTwist ψ ⋙ shiftFunctor _ n).mapIso (i₃.app Φ)

end SatakeTheory.MainEquivalence

end
