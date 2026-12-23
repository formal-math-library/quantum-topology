import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.VacuumChart.ClassSlice
import Canon.Lemmas.SatakeTheory.VacuumChart.RootSlice

/-!
# Charts of the gerbe of square roots that meet given classes in one point

A square root of a line at a bundle has a smooth chart around it with as many coordinates as the
bundle has deformations. Finitely many roots at bundles with equally many deformations have
unramified charts with this number of coordinates. So the chart can be cut to an open part that
meets the classes of these roots in its centre only.

## Main results

* `SatakeTheory.CoarseFunctor.exists_slice_root`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry RightComodule HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : TwoChartCover X.hom} {r : ℕ} {e : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (e j) = ∑ i, e i ⊗ₜ d i j)
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

include hH hd

/-- **Charts around a root that meet given classes in one point only.** -/
theorem exists_slice_root {Q : SquareRootPoint L} (B : Restriction D Q.point)
    {z : Q.point.algebra →ₐ[k] k} (hz : Function.Bijective z)
    {T : TwoChartTorsor H D.toTwoChartCurve k} (h : TwoChartTorsor.Hom z B.family T)
    {ι : Type*} [Finite ι] {Q' : ι → SquareRootPoint L} (B' : ∀ i, Restriction D (Q' i).point)
    {z' : ∀ i, (Q' i).point.algebra →ₐ[k] k} (hz' : ∀ i, Function.Bijective (z' i))
    {T' : ι → TwoChartTorsor H D.toTwoChartCurve k}
    (h' : ∀ i, TwoChartTorsor.Hom (z' i) (B' i).family (T' i))
    (hT : ∀ i, deformationRank d (T' i) = deformationRank d T) :
    ∃ S : AffineSpaceChart (squareRootGerbe L) Q (deformationRank d T),
      (∀ i, S.weight i = 0) ∧
      ∀ i {y : SquareRootPoint L} (_ : Q' i ⟶ y) (v : S.point ⟶ y)
        (s : (squareRootGerbe L).p.obj S.point),
          ((squareRootGerbe L).p.map S.slice).hom s = 0 →
            ((squareRootGerbe L).p.map v).hom s = 0 := by
  obtain ⟨S, hS, -⟩ := exists_sliceChart_root hH hd B hz h
  choose S' hS' hS'' using fun i ↦ hT i ▸ exists_sliceChart_root hH hd (B' i) (hz' i) (h' i)
  have := S.smooth
  exact exists_slice (X := squareRootGerbe L) S hS
    (exists_smooth_coproduct_of_lifting hH L S.hasInfinitesimalLifting) S' hS' hS''

end SatakeTheory.CoarseFunctor
