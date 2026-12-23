import Canon.Lemmas.LanglandsTheory.LoopFamilies.Discs
import Canon.Lemmas.MainEquivalence.Regular.FramePoints
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.MainEquivalence.Uniformisation.ChartFrames
import Canon.MainEquivalence.BundleDegree

/-!
# Degrees of a bundle on two charts

A degree of a bundle on a curve is the type of its reduction to a Borel subgroup near the generic
point. On two charts of the curve the reduction is a rational point of the bundle, and points of the
Borel subgroup that make it regular at all places.

## Main results

* `SatakeTheory.MainEquivalence.IsDegree.exists_borelForm`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsStatement
  MonoidalCategory Opposite
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {ι Λ Y : Type*}
  [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {d : Λ →+ ℤ}

/-- **A degree of a bundle** is that of points of the Borel subgroup that make a rational point of
its restriction to any two charts regular at all places. -/
theorem IsDegree.exists_borelForm (h : IsDegree b T d) :
    ∃ β : D.BorelForm (FunctionField X) b, β.degree = d ∧
      ∀ {C : TwoChartCover X.hom} (B : Restriction C ⟨.of k k, T⟩),
        ∃ q : B.family.RationalPoint (FunctionField.ofOverlap C),
          ∀ x, (q.act (β.point x)).IsRegularAt x := by
  obtain ⟨s, β, hd, h⟩ := h
  refine ⟨β, hd, fun B ↦ ?_⟩
  obtain ⟨q, rfl⟩ := (bijective_ofPoint B).2 s
  refine ⟨q, fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq x
  obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer x
  exact (isRegularAt_act_iff ht _).2 (h ht)

end SatakeTheory.MainEquivalence

end
