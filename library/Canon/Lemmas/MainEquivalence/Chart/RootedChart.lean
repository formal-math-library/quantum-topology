import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.MainEquivalence.Chart.ExponentialChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# Charts along exponentials of the gerbe of square roots

A line on the stack of bundles that has a generator on a chart along exponentials has a square root
there: the chart is one of the gerbe of square roots.

## Main definitions

* `SatakeTheory.CoarseFunctor.RootedChart`: these charts.
* `SatakeTheory.CoarseFunctor.RootedChart.rootPoint`: their points of the gerbe.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **A chart along exponentials of the gerbe of square roots** of a line `L` on the stack of
bundles. -/
structure RootedChart (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    (T₀ : TwoChartTorsor H C.toTwoChartCurve k) (R : Type u) [CommRing R] [Algebra k R] (d n : ℕ)
    extends ExponentialChart T₀ R d n where
  /-- The bundles on the curve. -/
  torsor : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of toExponentialChart.functions)).asOver (Spec (.of k)))
  /-- Their restriction to the first chart of the curve. -/
  map₀ : toExponentialChart.bundles.P₀.torsor.tot ⟶ torsor.tot
  /-- Their restriction to the second chart of the curve. -/
  map₁ : toExponentialChart.bundles.P₁.torsor.tot ⟶ torsor.tot
  isRealisation : IsRealisation torsor toExponentialChart.bundles map₀ map₁
  /-- A generator of the line. -/
  generator : L.module (⟨.of k toExponentialChart.functions, torsor⟩ : BunPoint X _)
  span_generator : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj
    (⟨.of k toExponentialChart.functions, torsor⟩ : BunPoint X _)) {generator} = ⊤

namespace RootedChart

variable {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : RootedChart L T₀ R d n)

/-- **The point of the gerbe** over the chart. -/
def rootPoint : SquareRootPoint L := .ofGenerator _ V.generator V.span_generator

/-- The bundles of the chart as a restriction of those on the curve. -/
def restriction : Restriction C V.rootPoint.point :=
  ⟨V.bundles, V.map₀, V.map₁, V.isRealisation⟩

end RootedChart

end SatakeTheory.CoarseFunctor
