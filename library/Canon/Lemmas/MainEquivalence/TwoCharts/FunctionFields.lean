import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Coordinates
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# The function field of a curve with two charts

## Main result

* `SatakeTheory.MainEquivalence.exists_functionField`: two charts of a curve with the function field.
-/

noncomputable section

universe u

open AlgebraicGeometry ClassicalLanglands CurveField TensorProduct CategoryTheory
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace SatakeTheory.MainEquivalence

/-- **Two charts of a curve**, with the function field and the degree of the coordinate. -/
theorem exists_functionField {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ (C : TwoChartCover X.hom) (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : IsCurveField k F)
      (ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F) (δ : ℕ), TwoChartCurve.IsFunctionField ψ ∧
        (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))) := by
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover_etale X.hom
  have := isDedekindDomain_self_tensor k C.toTwoChartCurve.A₀
  have := isDedekindDomain_self_tensor k C.toTwoChartCurve.A₁
  have := C.toTwoChartCurve.isDomain (K := k)
  have hψ := C.toTwoChartCurve.isFunctionField_fractionRing
  have := hψ.isCurveField
  exact ⟨C, _, _, _, this, _, _, hψ, Int.toNat_of_nonneg
    (poleDivisor_spec (k := k) hψ.transcendental).2.2.le⟩

end SatakeTheory.MainEquivalence

end
