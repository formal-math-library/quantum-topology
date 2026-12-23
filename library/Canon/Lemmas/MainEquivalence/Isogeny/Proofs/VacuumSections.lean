import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# Vacuum coefficients are corepresented by compact objects

## Main results

* `SatakeTheory.MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra DerivedGeometry.Prestack SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Vacuum coefficients are corepresented by compact objects.** -/
theorem isCompactlyCorepresented_of_isVacuumCoefficient {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} (hH : IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
    {θ : X.left.Modules} {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : IsVacuumCoefficient P θ coeff) : IsCompactlyCorepresented coeff := by
  obtain ⟨F, χ, e, d, V, _, i, -, -, he, -, hc⟩ := hc
  exact ((coefficient_clauses hH _ χ he _).2 coeff hc).2.2

end SatakeTheory.MainEquivalence

end
