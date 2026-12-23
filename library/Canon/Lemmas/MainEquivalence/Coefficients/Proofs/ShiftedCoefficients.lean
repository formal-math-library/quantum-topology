import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartShifts

/-!
# Coefficients of shifted crystals

The coefficient of a shifted half-twisted crystal is the shifted coefficient.

## Main results

* `MainEquivalence.CoefficientDatum.nonempty_shift_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence.CoefficientDatum

/-- **Coefficients commute with shifts.** -/
theorem nonempty_shift_coefficient_iso {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
    [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {L : StackLine (bunStack X G)} (D : CoefficientDatum π j L) [Algebra.Smooth k D.type.algebra]
    (b : BundlesOfType X π D.type) [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    (s : ℤ) :
    Nonempty (shiftFunctor _ s ⋙ D.coefficient b ≅ D.coefficient b ⋙ shiftFunctor _ s) := by
  obtain ⟨_⟩ := Joint.nonempty_commShift_chartComplex (D.point.obj b)
  exact ⟨(ofHalfTwisted L ⋙ Joint.chartComplex (D.point.obj b) ⋙
    Joint.exponentialTwist (D.toPoint b (D.function b)) ⋙
      Joint.directImage (b.hom.map ≫ D.toPoint b).hom).commShiftIso s⟩

end MainEquivalence.CoefficientDatum
