import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsContractible
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.DeRhamPresentable

/-!
# Presentable categories of D-modules, from the points over reduced algebras

If the paths of points of a prestack in groupoids over the indices of every reduced algebra are
contractible, the sheaves on its de Rham prestack form a presentable symmetric monoidal
infinity-category.

## Main results

* `SatakeTheory.RankOne.exists_isPresentable_qcoh_deRham_of_reduced`
* `SatakeTheory.RankOne.exists_isPresentable_qcoh_deRham_of_isFiltered`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [CharZero k] (N : ClassicalPrestack k)
  (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))

include hN

/-- **Sheaves on the de Rham prestack form a presentable infinity-category** if the paths of points
over the indices of reduced algebras are contractible. -/
theorem exists_isPresentable_qcoh_deRham_of_reduced
    (h : ∀ (A : CommAlgCat.{u} k) [IsReduced A] {y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌},
      N.pointsProjection.app _ y = nerveEquiv.symm A →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone A)) y)) :
    ∃ h : Quasicategory (Prestack.QCoh N.deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh N.deRham : SSet.{u + 1}) h :=
  N.exists_isPresentable_qcoh_deRham hN fun S _ hy => h (ReducedPoints.sliceTarget S) hy

variable (h : ∀ y : N.obj, IsReduced (N.p.obj y) → IsFiltered (ReducedPoints.IndexedOver N.p y))

include h

/-- **Sheaves on the de Rham prestack form a presentable infinity-category** if the points with a
morphism to a given one over a reduced algebra form a filtered category. -/
theorem exists_isPresentable_qcoh_deRham_of_isFiltered :
    ∃ h : Quasicategory (Prestack.QCoh N.deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh N.deRham : SSet.{u + 1}) h :=
  exists_isPresentable_qcoh_deRham_of_reduced N hN fun A _ _ hy =>
    ReducedPoints.isContractible_conePoints_pointsProjection N h A hy

end SatakeTheory.RankOne
