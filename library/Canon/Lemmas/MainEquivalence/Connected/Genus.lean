/-
The genus of a curve over an extension of the ground field.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedDegree

/-!
# The genus over an extension of the ground field

The genus of a curve on two charts does not change when the ground field is extended.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.genus_eq`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k K F : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} [Field K] [IsAlgClosed K]
  [Algebra k K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] [Field F]
  [Algebra K F] {ψ : K ⊗[k] C.A →ₐ[K] F}

/-- **The genus does not change** over an extension of the ground field. -/
theorem IsFunctionField.genus_eq (hψ : IsFunctionField ψ) (F₀ : Type u) [Field F₀] [Algebra k F₀]
    [Algebra C.A F₀] [IsScalarTower k C.A F₀] [IsFractionRing C.A F₀] : genus K F = genus k F₀ := by
  have := hψ.isCurveField
  have := C.isCurveField F₀
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (C.transcendental_coordField F₀)
  obtain ⟨e₀⟩ := C.nonempty_ker_equiv_H0 hP₀ hP₁ 0
  obtain ⟨e₁⟩ := C.nonempty_quotient_equiv_H1 hP₀ hP₁ 0
  have h := hψ.degree_poleDivisor 0
  have h' := chi_divisorLattice (0 • poleDivisor (k := k) (C.coordField F₀))
  rw [e₀.finrank_eq, e₁.finrank_eq] at h
  simp only [zero_smul, chi, degree, Finsupp.sum_zero_index] at h h'
  omega

end ClassicalLanglands.Picard.TwoChartCurve
