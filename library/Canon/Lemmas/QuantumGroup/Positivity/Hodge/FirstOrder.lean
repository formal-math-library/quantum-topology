/-
Operators built from the exterior derivative are of first order.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Approximation

/-!
# Operators of first order

An operator on global forms that is the exterior derivative, or the exterior derivative between
two smooth fields of linear operators on forms, is of first order: its symbol at the coordinate
`i` is the product by `dx_i` between the two fields, and its part of order zero comes from the
derivative of the inner field.

* `HodgeRiemann.HodgeStar.isFirstOrder_of_extD`: the exterior derivative.
* `HodgeRiemann.HodgeStar.exists_isFirstOrder`: the exterior derivative between two fields.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ}

/-- The exterior derivative of a field of operators applied to a field of forms. -/
theorem extD_clm_apply {G : (Fin d → ℂ) → Form d →L[ℝ] Form d} {f : (Fin d → ℂ) → Form d}
    {z : Fin d → ℂ} (hG : DifferentiableAt ℝ G z) (hf : DifferentiableAt ℝ f z) :
    extD (fun y => G y (f y)) z = (∑ a, coordForm a * G z (fderiv ℝ f z (coordVec a))) +
      ∑ a, coordForm a * fderiv ℝ G z (coordVec a) (f z) := by
  rw [extD, ← Finset.sum_add_distrib, fderiv_clm_apply hG hf]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, mul_add]

end Form

namespace HodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (S : HodgeStar X) {k l : ℕ}
  {D : S.Smooth k →ₗ[ℝ] S.Smooth l}

/-- The exterior derivative is of first order, with constant symbol. -/
theorem isFirstOrder_of_extD (hD : ∀ p, S.toForm l (D p) = ChartAtlas.extD (S.toForm k p)) :
    S.IsFirstOrder D (fun _ i _ => Form.mulCLM d (Form.coordForm i)) (fun _ _ => 0) where
  contDiff_symbol _ _ := contDiff_const
  contDiff_zeroOrder _ := contDiff_const
  toForm_apply p σ z := by
    rw [hD, ChartAtlas.extD, Form.extD, zero_apply, add_zero]
    rfl

/-- The exterior derivative between two smooth fields of operators is of first order. -/
theorem exists_isFirstOrder {G₁ G₂ : ι → (Fin d → ℂ) → Form d →L[ℝ] Form d}
    (h₁ : ∀ σ, ContDiff ℝ ∞ (G₁ σ)) (h₂ : ∀ σ, ContDiff ℝ ∞ (G₂ σ))
    (hD : ∀ p σ z, S.toForm l (D p) σ z =
      G₂ σ z (Form.extD (fun y => G₁ σ y (S.toForm k p σ y)) z)) :
    ∃ a b, S.IsFirstOrder D a b :=
  ⟨fun σ i z => (G₂ σ z).comp ((Form.mulCLM d (Form.coordForm i)).comp (G₁ σ z)),
    fun σ z => ∑ i, (G₂ σ z).comp
      ((Form.mulCLM d (Form.coordForm i)).comp (fderiv ℝ (G₁ σ) z (Form.coordVec i))),
    fun σ _ => (h₂ σ).clm_comp (contDiff_const.clm_comp (h₁ σ)),
    fun σ => ContDiff.sum fun _ _ =>
      (h₂ σ).clm_comp (contDiff_const.clm_comp (DiracSystem.contDiff_fderiv_apply (h₁ σ) _)),
    fun p σ z => by
      rw [hD, Form.extD_clm_apply ((h₁ σ).differentiable (by simp) z)
        (((S.toForm_mem p).1.1 σ).differentiable (by simp) z), map_add, map_sum, map_sum,
        _root_.sum_apply]
      rfl⟩

end HodgeStar

end HodgeRiemann
