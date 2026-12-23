import Canon.Lemmas.DerivedGeometry.PerfectStacks.ChartCovers
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem

/-!
# Finite covers of a quasi-compact derived scheme by charts of a given kind

On a prestack with affine diagonal and finitely many affine Zariski opens containing the points
with values in fields, charts of a kind that occurs around every such point can be chosen
finitely many.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_finset_chart_cover`: the cover.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Prestack k}

/-- The ring of a dg point is a field exactly when that of its point is one. -/
theorem isField_schemeRing_iff (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    IsField (schemeRing y) ↔ IsField (pointRing (animatedAlgebras.piZero k) X.proj y.1.1) :=
  ⟨fun h => (dgPoints.piZeroEquiv y).symm.toRingEquiv.toMulEquiv.isField h,
    fun h => (dgPoints.piZeroEquiv y).toRingEquiv.toMulEquiv.isField h⟩

/-- **A finite cover by charts of a given kind**, when each point with values in a field lies in
one. -/
theorem exists_finset_chart_cover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    (P : AffineChart X → Prop)
    (hP : ∀ y ∈ (schemeChartSystem hT hdiag).fieldPoints, ∃ b, P b ∧ y ∈ schemePoints b) :
    ∃ t : Finset (AffineChart X), (∀ b ∈ t, P b) ∧
      ∀ y ∈ (schemeChartSystem hT hdiag).fieldPoints, ∃ b ∈ t, y ∈ schemePoints b := by
  classical
  obtain ⟨n, c, hc, hfield⟩ := exists_dgPoints_cover hT hcov
  refine (schemeChartSystem hT hdiag).exists_finset_cover P
    (Finset.univ.image fun i => (⟨c i, hc i⟩ : AffineChart X)) (fun y hy => ?_) hP
  obtain ⟨i, e⟩ := hfield y.1.1 ((isField_schemeRing_iff y).1 hy.2)
  exact ⟨⟨c i, hc i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i), e⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
