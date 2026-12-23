import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SmallMappingSpaces

/-!
# Presentable crystals on products

Crystals on a prestack whose points are essentially small and descend to subalgebras of finite type
are presentably symmetric monoidal.  This holds for products of schemes with the gerbes of square
roots of lines on stacks of bundles.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasSmallDescent`: the condition on the points, with its products.
* `SatakeTheory.MainEquivalence.HasSmallDescent.isPresentablySymmetricMonoidal`: the crystals.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry LanglandsStatement
  ClassicalLanglands
open AlgebraicGeometry hiding IsReduced
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The points of a prestack are essentially small and descend to subalgebras of finite type. -/
structure HasSmallDescent {k : Type u} [CommRing k] (N : ClassicalPrestack k) : Prop where
  essentiallySmall (R : CommAlgCat.{u} k) : EssentiallySmall.{u} (N.p.Fiber R)
  hasDescent (y : N.obj) : IsReduced (N.p.obj y) → HasDescent N y

namespace HasSmallDescent

/-- Products. -/
theorem prod {k : Type u} [CommRing k] {M N : ClassicalPrestack k} (hM : HasSmallDescent M)
    (hN : HasSmallDescent N) : HasSmallDescent (M.prod N) where
  essentiallySmall R :=
    have := hM.1 R
    have := hN.1 R
    essentiallySmall_fiber_prod R
  hasDescent y hy := .prod (hM.2 _ hy) (hN.2 _ (y.base_eq ▸ hy))

variable {k : Type u} [Field k]

/-- Points of schemes. -/
theorem schemePoints (S : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType S.hom]
    [IsSeparated S.hom] : HasSmallDescent (schemePointsPrestack S) where
  essentiallySmall R := essentiallySmall_fiber_ofFunctor _ R
  hasDescent y hy :=
    have : IsReduced y.1 := hy
    .ofFunctor y.2 (ReducedPoints.exists_algebraPoints_descends S y.1 y.2)
      (ReducedPoints.injective_algebraPoints_map S y.1)

variable [CharZero k]

/-- **Crystals on such a prestack** are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal [Quasicategory (DGAlgebra k)] {N : ClassicalPrestack k}
    (h : HasSmallDescent N) : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      N.deRham).IsPresentablySymmetricMonoidal.{u} :=
  N.isPresentablySymmetricMonoidal_qcoh_deRham h.1 (fun S _ hy =>
    ReducedPoints.isContractible_conePoints_pointsProjection _ (fun z hz => (h.2 z hz).isFiltered)
      (ReducedPoints.sliceTarget S) hy) _

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- Roots of lines on stacks of bundles. -/
theorem roots (hG : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (L : StackLine (bunStack X (hopfGroup k H))) :
    HasSmallDescent (squareRootGerbe L) where
  essentiallySmall R :=
    have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
    have := essentiallySmall_fiber_bunStack (X := X) (H := H) R
    essentiallySmall_fiber_squareRootGerbe L R
  hasDescent y _ := hasDescent_squareRootGerbe hG L y

end HasSmallDescent

end SatakeTheory.MainEquivalence

end
