import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeForms
import Canon.Lemmas.MainEquivalence.Regular.BorelForm

/-!
# Every bundle on a curve has a degree

## Main results

* `SatakeTheory.MainEquivalence.isDegree_iff`: degrees on two charts of the curve.
* `SatakeTheory.MainEquivalence.exists_isDegree`: each bundle has a degree.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsStatement
  MonoidalCategory Opposite
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {ι Λ Y : Type*}
  [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **Degrees of a bundle on two charts.** -/
theorem isDegree_iff [Algebra.FinitePresentation k H] {C : TwoChartCover X.hom}
    (B : Restriction C (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))) {d : Λ →+ ℤ} :
    IsDegree b T d ↔ ∃ (s : B.family.RationalPoint (FunctionField.ofOverlap C))
      (β : D.BorelForm (FunctionField X) b), β.degree = d ∧
        ∀ x, (s.act (β.point x)).IsRegularAt x := by
  refine ⟨fun h ↦ ?_, fun ⟨s, β, hd, h⟩ ↦
    ⟨.ofPoint B s, β, hd, fun ht ↦ (isRegularAt_act_iff ht _).1 (h _)⟩⟩
  obtain ⟨β, hd, h⟩ := h.exists_borelForm
  obtain ⟨s, hs⟩ := h B
  exact ⟨s, β, hd, hs⟩

variable (b T) in
/-- **Every bundle has a degree.** -/
theorem exists_isDegree [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [Finite ι] [Module.Finite ℤ Λ] [D.P.IsReduced] (hH : IsReductive k H) :
    ∃ d, IsDegree b T d := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  have := hH.1
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))
  obtain ⟨s⟩ := TwoChartTorsor.nonempty_rationalPoint hH B.family
    (isFunctionField_ofOverlap C).injective
  obtain ⟨β, hβ⟩ := s.exists_borelForm (D := D) b
  exact ⟨β.degree, (isDegree_iff B).2 ⟨s, β, rfl, hβ⟩⟩

end SatakeTheory.MainEquivalence

end
