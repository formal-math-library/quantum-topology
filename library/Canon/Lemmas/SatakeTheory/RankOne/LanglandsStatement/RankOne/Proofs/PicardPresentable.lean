import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardPoints.CurveCharts
import Canon.Lemmas.SatakeTheory.RankOne.Proofs.ReducedPaths

/-!
# Crystals on the Picard stack of a curve are presentable

The line bundles on a curve over algebras form essentially small groupoids and, over reduced
algebras, descend to subalgebras of finite type, so sheaves on the de Rham prestack of the Picard
stack form a presentably symmetric monoidal infinity-category.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `LanglandsStatement.RankOne.exists_isPresentable_qcoh_picardPrestack_deRham`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry AlgebraicGeometry ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on the de Rham prestack of the Picard stack of a curve form a presentable
infinity-category.** -/
theorem exists_isPresentable_qcoh_picardPrestack_deRham :
    ∃ h : Quasicategory (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) h :=
  SatakeTheory.RankOne.exists_isPresentable_qcoh_deRham_of_isFiltered (picardPrestack X)
    (essentiallySmall_fiber_picardPrestack X)
    fun z hz => @isFiltered_indexedOver_picardPrestack _ _ X _ _ z hz

end SatakeTheory.RankOne.LanglandsStatement.RankOne
