import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Genus
import Canon.Lemmas.MainEquivalence.Connected.Genus
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.CurveGenus

/-!
# The genus of a curve through the functions on two charts

## Main result

* `SatakeTheory.MainEquivalence.genus_eq_curveGenus`: the genus of the field of fractions of the
  functions on the overlap of two charts is that of the curve.
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands CurveField TensorProduct
open ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The genus through two charts.** -/
theorem genus_eq_curveGenus (C : TwoChartCover X.hom) (F : Type u) [Field F] [Algebra k F]
    [Algebra C.toTwoChartCurve.A F] [IsScalarTower k C.toTwoChartCurve.A F]
    [IsFractionRing C.toTwoChartCurve.A F] : genus k F = curveGenus X := by
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := C.nonempty_inf
  let _ : Algebra C.toTwoChartCurve.A X.left.functionField :=
    (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A X.left.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants X.hom (C.U₀ ⊓ C.U₁) c).symm
  have : IsFractionRing C.toTwoChartCurve.A X.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.left (C.U₀ ⊓ C.U₁)
      (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  let e := Algebra.TensorProduct.lid k C.toTwoChartCurve.A
  have hψ : TwoChartCurve.IsFunctionField ((IsScalarTower.toAlgHom k C.toTwoChartCurve.A
      X.left.functionField).comp e.toAlgHom) :=
    ⟨(IsFractionRing.injective _ _).comp e.injective, fun z ↦ by
      obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective C.toTwoChartCurve.A z
      exact ⟨e.symm a, e.symm b, by simpa using h.symm⟩⟩
  exact (hψ.genus_eq F).symm

end SatakeTheory.MainEquivalence

end
