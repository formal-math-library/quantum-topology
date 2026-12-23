import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Fields
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.MainEquivalence.GenusOne.GeneralConnection
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.CurveGenus

/-!
# Charts of a curve with fields of coordinates

A smooth projective curve in characteristic zero has two charts with étale coordinates. The fields
dual to them act on the field of functions.

## Main results

* `MainEquivalence.exists_coordinateFrame`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet ClassicalLanglands ClassicalLanglands.CurveBridge CurveField
open CategoryTheory TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation_tmul)
open SatakeTheory.MainEquivalence (curveGenus)

namespace MainEquivalence

/-- **A curve has two charts with fields dual to coordinates** and a field of functions with their
derivation. -/
theorem exists_coordinateFrame {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ (C : TwoChartCover X.hom) (E : C.toTwoChartCurve.CoordinateFields) (F : Type u) (_ : Field F)
      (_ : Algebra k F) (_ : IsCurveField k F) (ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F)
      (d : Derivation k F F), E.IsDual ∧ TwoChartCurve.IsFunctionField ψ ∧
        (∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a)) ∧ genus k F = curveGenus X := by
  obtain ⟨C, ⟨_, φ₀, h₀⟩, ⟨_, φ₁, h₁⟩, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨E, e₀, e₁⟩ := C.toTwoChartCurve.exists_coordinateFields φ₀ φ₁ h₀ h₁
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : IsIntegral X.left := isIntegral_of_connected X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  have := C.nonempty_inf
  let _ := (constants X.hom (C.U₀ ⊓ C.U₁)).toAlgebra
  let g : C.toTwoChartCurve.A →ₐ[k] X.left.functionField :=
    { (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom with
      commutes' := germToFunctionField_constants X.hom (C.U₀ ⊓ C.U₁) }
  have hC := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have := functionField_isFractionRing_of_isAffineOpen X.left _ hC
  let ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] X.left.functionField :=
    g.comp (Algebra.TensorProduct.lid k _).toAlgHom
  have hψ : TwoChartCurve.IsFunctionField ψ :=
    ⟨(X.left.germToFunctionField_injective _).comp (Algebra.TensorProduct.lid k _).injective,
      fun z ↦ by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective Γ(X.left, C.U₀ ⊓ C.U₁) z
        exact ⟨1 ⊗ₜ a, 1 ⊗ₜ b, congrArg₂ (· / ·) (congrArg g (one_smul k a)).symm
          (congrArg g (one_smul k b)).symm⟩⟩
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  obtain ⟨d, hd, -⟩ := hψ.exists_derivation E
  exact ⟨C, E, _, _, _, inferInstance, ψ, d, ⟨⟨φ₀, h₀, e₀⟩, φ₁, h₁, e₁⟩, hψ,
    fun a ↦ (hd _).trans (congrArg ψ (baseDerivation_tmul ..)), rfl⟩

end MainEquivalence

end
