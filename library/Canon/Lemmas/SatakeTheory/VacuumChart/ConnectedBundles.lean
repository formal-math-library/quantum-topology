import Canon.Lemmas.LanglandsStatement.Whittaker.ConnectedCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm

/-!
# Connected charts of the stack of bundles

Bundles on a curve are the families of torsors on the two charts of a cover. So a chart of the stack
of bundles is connected along a closed subset if it is so as a chart of these families.

## Main result

* `SatakeTheory.CoarseFunctor.isConnectedAlong_of_restriction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (chartFamilies)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- **Connectedness along a closed subset** does not change between families on two charts and
bundles. -/
theorem isConnectedAlong_of_restriction {a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (A : Restriction C a) {I : Ideal ((chartFamilies H C.toTwoChartCurve).p.obj A.obj)}
    (h : IsConnectedAlong (X := chartFamilies H C.toTwoChartCurve) A.obj I) :
    IsConnectedAlong (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) a I := by
  intro y hy f g hg
  let Y := restriction C y
  obtain ⟨t, f', g', r₁, r₀, ht, hI, h₁, h₂, h₀⟩ := h (y := Y.obj) hy (A.arrow Y f) (A.arrow Y g) hg
  obtain ⟨b, B, rfl⟩ := Restriction.exists_obj_eq t
  obtain ⟨f', rfl⟩ := (A.arrow_bijective B).2 f'
  obtain ⟨g', rfl⟩ := (A.arrow_bijective B).2 g'
  obtain ⟨r₁, rfl⟩ := (B.arrow_bijective Y).2 r₁
  obtain ⟨r₀, rfl⟩ := (B.arrow_bijective Y).2 r₀
  have hY := (A.arrow_bijective Y).1
  exact ⟨b, f', g', r₁, r₀, ht, hI, hY ((A.arrow_comp B Y f' r₁).trans h₁),
    hY ((A.arrow_comp B Y g' r₁).trans h₂),
    hY ((A.arrow_comp B Y f' r₀).trans (h₀.trans (A.arrow_comp B Y g' r₀).symm))⟩

end SatakeTheory.CoarseFunctor
