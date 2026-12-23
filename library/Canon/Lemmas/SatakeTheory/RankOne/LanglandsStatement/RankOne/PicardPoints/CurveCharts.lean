import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardPoints.Descend

/-!
# The points of the Picard stack of a curve descend

A smooth projective curve has two charts, and its base changes to algebras have natural models on
them, so the line bundles on these form essentially small groupoids and descend to subalgebras of
finite type.

## Main results

* `LanglandsStatement.RankOne.essentiallySmall_fiber_picardPrestack`
* `LanglandsStatement.RankOne.isFiltered_indexedOver_picardPrestack`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open ClassicalLanglands ClassicalLanglands.Picard
  _root_.AlgebraicGeometry.LineBundleTensor SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor
open scoped TensorProduct CategoryTheory.Bicategory

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The map of schemes under a map of algebras is the product with that of spectra. -/
theorem baseMap_eq_whiskerLeft {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    baseMap (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
        (H := (algSpec (CommRingCat.of k)).rightOp) f = (X ◁ specOverMap f.hom).left :=
  congrArg (fun m => (X ◁ m).left)
    (show (algSpec (CommRingCat.of k)).map f.op = specOverMap f.hom from
      Over.OverMorphism.ext rfl)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The natural models of the base changes of a curve on two charts. -/
def curveChartFamily (C : TwoChartCover X.hom) :
    ChartFamily (tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (algSpec (CommRingCat.of k)).rightOp C.toTwoChartCurve where
  model R := C.model R
  preimage_U₀ f := by
    rw [baseMap_eq_whiskerLeft]
    exact (C.preimage_model_U₀ f.hom).ge
  preimage_U₁ f := by
    rw [baseMap_eq_whiskerLeft]
    exact (C.preimage_model_U₁ f.hom).ge
  appLE_e₀ f h z := by
    revert h
    rw [baseMap_eq_whiskerLeft]
    exact fun _ => C.appLE_model_e₀ f.hom z
  appLE_e₁ f h z := by
    revert h
    rw [baseMap_eq_whiskerLeft]
    exact fun _ => C.appLE_model_e₁ f.hom z
  appLE_e f h z := by
    revert h
    rw [baseMap_eq_whiskerLeft]
    exact fun _ => C.appLE_model_e f.hom z

variable (X)

/-- **The line bundles on a curve over an algebra form an essentially small groupoid.** -/
theorem essentiallySmall_fiber_picardPrestack (R : CommAlgCat.{u} k) :
    EssentiallySmall.{u} ((picardPrestack X).p.Fiber R) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact (curveChartFamily C).essentiallySmall_fiber (isGroupoid_picardPoints X) R

/-- **The descended points of a line bundle on a curve over a reduced algebra form a filtered
category.** -/
theorem isFiltered_indexedOver_picardPrestack (y : (picardPrestack X).obj)
    [hy : _root_.IsReduced ((picardPrestack X).p.obj y)] :
    IsFiltered (ReducedPoints.IndexedOver (picardPrestack X).p y) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  exact @ChartFamily.isFiltered_indexedOver _ _ _ _ _ _ _ (curveChartFamily C)
    (isGroupoid_picardPoints X) y hy

end SatakeTheory.RankOne.LanglandsStatement.RankOne
