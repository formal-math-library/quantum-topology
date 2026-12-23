import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameOperator
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Stokes' theorem against test functions

A continuously differentiable form is a weak primitive of its exterior derivative.

## Main results

* `Canon.EquivariantForm.isWeakPrimitive_extDeriv`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped ContDiff

namespace Canon.EquivariantForm

/-- A continuously differentiable form is a weak primitive of its exterior derivative. -/
theorem isWeakPrimitive_extDeriv {q : ℕ} {U : Set Space} (hU : IsOpen U) {η : Form q}
    (hη : ContDiffOn ℝ 1 η U) : IsWeakPrimitive U (fun v => extDeriv η v) η := by
  have hηu : ∀ u : Fin q → Space, ContDiffOn ℝ 1 (fun v => η v u) U := fun u =>
    (ContinuousAlternatingMap.apply ℝ Space Sl2 u).contDiff.comp_contDiffOn hη
  refine ⟨fun u => (hηu u).continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφ hφc hφs u
  have hφd : ∀ e : Space, Continuous fun v => fderiv ℝ φ v e := fun e =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero : ∀ v ∉ tsupport φ, φ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hint : ∀ {a : Space → ℝ} {b : Space → Sl2}, Continuous a → (∀ v ∉ tsupport φ, a v = 0) →
      ContinuousOn b U → Integrable fun v => a v • b v := by
    intro a b ha ha0 hb
    have hsub : tsupport (fun v => a v • b v) ⊆ tsupport φ := closure_minimal
      (fun v hv => by_contra fun h => hv (by simp [ha0 v h])) (isClosed_tsupport _)
    exact (continuous_of_tsupport fun v hv => (ha.continuousAt).smul
      (hb.continuousAt (hU.mem_nhds (hφs (hsub hv))))).integrable_of_hasCompactSupport
        (hφc.of_isClosed_subset (isClosed_tsupport _) hsub)
  have hd : ∀ j : Fin (q + 1), ContinuousOn
      (fun v => fderiv ℝ (fun w => η w (u ∘ j.succAbove)) v (u j)) U := fun j =>
    ((hηu _).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hparts : ∀ j : Fin (q + 1),
      ∫ v, φ v • fderiv ℝ (fun w => η w (u ∘ j.succAbove)) v (u j) =
        -∫ v, fderiv ℝ φ v (u j) • η v (u ∘ j.succAbove) := fun j => by
    refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (hint (hφd _) (fun v hv => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hv (tsupport_fderiv_subset ℝ h)])
        (hηu _).continuousOn) (hint hφ.continuous hzero (hd j))
      (hint hφ.continuous hzero (hηu _).continuousOn)
      (fun v _ => (hφ.differentiable (by simp)) v) fun v hv => ?_
    exact ((hηu _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hφs hv))
  have hev : ∀ v, φ v • extDeriv η v u = ∑ j : Fin (q + 1),
      (-1 : ℝ) ^ (j : ℕ) • φ v • fderiv ℝ (fun w => η w (u ∘ j.succAbove)) v (u j) := fun v => by
    by_cases hv : v ∈ tsupport φ
    · rw [extDeriv_apply ((hη.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hφs hv))), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_comm]
      norm_num
      rfl
    · simp [hzero v hv]
  show ∫ v, φ v • extDeriv η v u = _
  rw [funext hev, integral_finsetSum _ fun j _ => by
    simpa only [Pi.smul_apply] using (hint hφ.continuous hzero (hd j)).fun_smul
      ((-1 : ℝ) ^ (j : ℕ)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, hparts j, smul_neg]

end Canon.EquivariantForm

end
