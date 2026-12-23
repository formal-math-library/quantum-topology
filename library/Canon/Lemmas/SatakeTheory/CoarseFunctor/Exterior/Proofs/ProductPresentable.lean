import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SmallMappingSpaces

/-!
# Crystals on bundles with a tuple of points are presentable

Roots of a line on the stack of bundles of a connected reductive group on a curve and tuples of
points of the curve descend to subalgebras of finite type, so the crystals on the product of the
gerbe of square roots with the tuples of points form a presentable infinity-category, and so do
those that are half-twisted along the first factor.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isPresentable_qcoh_gerbe_prod`
* `SatakeTheory.CoarseFunctor.exists_isPresentable_halfTwistedProd`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat InfinityFoundations
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory.CoarseFunctor

section Transfer

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- Pullback of crystals along the identification of the gerbe of the inverse image of a line to a
product with the product of the gerbe is an isomorphism. -/
theorem isIso_dmodPullback_gerbeToProd :
    IsIso (ClassicalPrestack.dmodPullback (Tori.gerbeToProd L T)) :=
  ⟨ClassicalPrestack.dmodPullback (Tori.prodToGerbe L T),
    by rw [← LanglandsTheory.dmodPullback_comp_eq, Tori.prodToGerbe_comp_gerbeToProd,
      Tori.dmodPullback_id],
    by rw [← LanglandsTheory.dmodPullback_comp_eq, Tori.gerbeToProd_comp_prodToGerbe,
      Tori.dmodPullback_id]⟩

end Transfer

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k (A := H)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (L : StackLine (bunStack X (hopfGroup k H))) (ι : Type u)
  [Finite ι]

include hG

/-- **Crystals on the gerbe of roots with a tuple of points are presentable.** -/
theorem exists_isPresentable_qcoh_gerbe_prod :
    ∃ h : Quasicategory
        (Prestack.QCoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u}
        (Prestack.QCoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham : SSet.{u + 1}) h := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  refine ClassicalPrestack.exists_isPresentable_qcoh_deRham (k := k) _ (fun R => ?_)
    fun S _ hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z hz => ?_) (ReducedPoints.sliceTarget S) hy
  · have := essentiallySmall_fiber_bunStack (X := X) (H := H) R
    have := essentiallySmall_fiber_squareRootGerbe L R
    have := essentiallySmall_fiber_ofFunctor
      ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι) R
    exact essentiallySmall_fiber_prod R
  · exact (HasDescent.prod (hasDescent_squareRootGerbe hG L _) (hasDescent_pointsStack X ι _
      (z.base_eq ▸ hz))).isFiltered

/-- **Half-twisted crystals on bundles with a tuple of points are presentable.** -/
theorem exists_isPresentable_halfTwistedProd :
    ∃ h : Quasicategory (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) h := by
  obtain ⟨h, hP⟩ := exists_isPresentable_qcoh_gerbe_prod hG L ι
  have := Prestack.quasicategory_qcoh (squareRootGerbe (Tori.prodLine L (pointsStack X ι))).deRham
  have := isIso_dmodPullback_gerbeToProd L (pointsStack X ι)
  obtain ⟨_, hH⟩ := exists_isPresentable_halfTwisted (Tori.prodLine L (pointsStack X ι))
    ⟨_, (isEquivalence_of_isIso_map (ClassicalPrestack.dmodPullback
      (Tori.gerbeToProd L (pointsStack X ι)))).isPresentable_iff.1 hP⟩
  have := Tori.isIso_halfTwistedProdTo L (pointsStack X ι)
  have : Quasicategory (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex _
  exact ⟨this, (isEquivalence_of_isIso_map
    (Tori.halfTwistedProdTo L (pointsStack X ι))).isPresentable_iff.2 hH⟩

end SatakeTheory.CoarseFunctor

end
