import Canon.Other.Proofs.Lemmas.Analysis.PlaneDet
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Jacobians of doubly periodic maps of the plane

A doubly periodic map of the plane has degree zero, so it has no zero when its Jacobian
determinant is positive at every zero.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff

namespace Canon

/-- The integral over a period square of `∂₁a ∂₂b - ∂₂a ∂₁b` is zero. -/
theorem integral_wedge_eq_zero {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 2 b)
    {T : ℝ} (pa₁ : ∀ z, a (z + (T, 0)) = a z) (pa₂ : ∀ z, a (z + (0, T)) = a z)
    (pb₁ : ∀ z, b (z + (T, 0)) = b z) (pb₂ : ∀ z, b (z + (0, T)) = b z) (s t : ℝ) :
    ∫ x in s..s + T, ∫ y in t..t + T,
      fderiv ℝ a (x, y) (1, 0) * fderiv ℝ b (x, y) (0, 1) -
        fderiv ℝ a (x, y) (0, 1) * fderiv ℝ b (x, y) (1, 0) = 0 := by
  have hdb : ∀ v, ContDiff ℝ 1 fun z => fderiv ℝ b z v := fun v =>
    (hb.fderiv_right (by norm_num)).clm_apply contDiff_const
  have pb : ∀ v z, fderiv ℝ b (z + (T, 0)) v = fderiv ℝ b z v ∧
      fderiv ℝ b (z + (0, T)) v = fderiv ℝ b z v := fun v z =>
    ⟨by rw [← fderiv_comp_add_right, funext pb₁], by rw [← fderiv_comp_add_right, funext pb₂]⟩
  set F : ℝ × ℝ → ℝ := fun z => a z * fderiv ℝ b z (0, 1) with hFdef
  set G : ℝ × ℝ → ℝ := fun z => -(a z * fderiv ℝ b z (1, 0)) with hGdef
  have hF : ContDiff ℝ 1 F := ha.mul (hdb _)
  have hG : ContDiff ℝ 1 G := (ha.mul (hdb _)).neg
  have key := integral2_divergence_prod_of_hasFDerivAt F G (fderiv ℝ F) (fderiv ℝ G) s t (s + T)
    (t + T) hF.continuous.continuousOn hG.continuous.continuousOn
    (fun x _ => (hF.differentiable one_ne_zero x).hasFDerivAt)
    (fun x _ => (hG.differentiable one_ne_zero x).hasFDerivAt)
    ((((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn
        |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hG0 : ∀ x, G (x, t + T) = G (x, t) := fun x => by
    have e : ((x, t + T) : ℝ × ℝ) = (x, t) + (0, T) := by simp
    rw [e]; simp only [hGdef, pa₂, (pb _ _).2]
  have hF0 : ∀ y, F (s + T, y) = F (s, y) := fun y => by
    have e : ((s + T, y) : ℝ × ℝ) = (s, y) + (T, 0) := by simp
    rw [e]; simp only [hFdef, pa₁, (pb _ _).1]
  simp only [hG0, hF0, sub_self, zero_add] at key
  refine Eq.trans ?_ key
  refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
  have hA := ha.differentiable one_ne_zero (x, y)
  have hB : ∀ v, DifferentiableAt ℝ (fun z => fderiv ℝ b z v) (x, y) :=
    fun v => (hdb v).differentiable one_ne_zero _
  have hsymm := (hb.contDiffAt (x := (x, y))).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hdd : DifferentiableAt ℝ (fderiv ℝ b) (x, y) :=
    (hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero _
  simp only [hFdef, hGdef, fderiv_fun_neg, fderiv_fun_mul hA (hB _),
    fderiv_clm_apply hdd (differentiableAt_const _)]
  simp [hsymm]
  ring

/-- A doubly periodic map of the plane has no zero if its Jacobian determinant is positive at
every zero. -/
theorem ne_zero_of_periodic_of_det_pos {p : ℝ × ℝ → ℝ × ℝ} (hp : ContDiff ℝ 2 p) {T : ℝ}
    (hT : 0 < T) (p₁ : ∀ z, p (z + (T, 0)) = p z) (p₂ : ∀ z, p (z + (0, T)) = p z)
    (hdet : ∀ z, p z = 0 → 0 < (fderiv ℝ p z).det) (z : ℝ × ℝ) : p z ≠ 0 := by
  intro hz
  set s := z.1 - T / 2 with hs
  set t := z.2 - T / 2 with ht
  set Q := Icc s (s + T) ×ˢ Icc t (t + T)
  have hJc : Continuous fun w => (fderiv ℝ p w).det := by
    simp only [det_prod_eq]
    have h :=
      fun v => (hp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (v : ℝ × ℝ)))
    exact (((h _).fst.mul (h _).snd).sub ((h _).fst.mul (h _).snd))
  have hK : IsCompact (Q ∩ {w | (fderiv ℝ p w).det ≤ 0}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hJc continuous_const)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ w ∈ Q ∩ {w | (fderiv ℝ p w).det ≤ 0}, δ ≤ ‖p w‖ :=
    hK.exists_forall_le' (f := fun w => ‖p w‖) (hp.continuous.norm.continuousOn)
      fun w hw => norm_pos_iff.2 fun h => (hdet w h).not_ge hw.2
  let ψ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set Ψ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, ψ u with hΨ
  have hΨd : ∀ x, HasDerivAt Ψ (ψ x) x := fun x =>
    (ψ.continuous).integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hΨ1 : ContDiff ℝ 1 Ψ :=
    contDiff_one_iff_deriv.2 ⟨fun x => (hΨd x).differentiableAt,
      (funext fun x => (hΨd x).deriv : deriv Ψ = ψ) ▸ ψ.continuous⟩
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  set a : ℝ × ℝ → ℝ := fun w => Ψ (p w).1 * ψ (p w).2 with hadef
  set b : ℝ × ℝ → ℝ := fun w => (p w).2 with hbdef
  have ha : ContDiff ℝ 1 a := (hΨ1.comp hp1.fst).mul (ψ.contDiff.comp hp1.snd)
  have hb : ContDiff ℝ 2 b := hp.snd
  have h0 := integral_wedge_eq_zero ha hb (T := T) (fun w => by simp [hadef, p₁])
    (fun w => by simp [hadef, p₂]) (fun w => by simp [hbdef, p₁]) (fun w => by simp [hbdef, p₂])
    s t
  set I : ℝ × ℝ → ℝ := fun w => ψ (p w).1 * ψ (p w).2 * (fderiv ℝ p w).det with hI
  have hIw : ∀ w, fderiv ℝ a w (1, 0) * fderiv ℝ b w (0, 1) -
      fderiv ℝ a w (0, 1) * fderiv ℝ b w (1, 0) = I w := fun w => by
    have hd := (hp1.differentiable one_ne_zero w).hasFDerivAt
    have e1 := (hΨd (p w).1).comp_hasFDerivAt w hd.fst
    have e2 :=
      ((ψ.contDiff (n := 1)).differentiable one_ne_zero (p w).2).hasDerivAt.comp_hasFDerivAt w
      hd.snd
    rw [show fderiv ℝ a w = _ from (e1.mul e2).fderiv, show fderiv ℝ b w = _ from hd.snd.fderiv]
    simp [hI, det_prod_eq]
    ring
  simp only [hIw] at h0
  have hIc : Continuous I := ((ψ.continuous.comp hp.continuous.fst).mul
    (ψ.continuous.comp hp.continuous.snd)).mul hJc
  have hI0 : ∀ w ∈ Q, 0 ≤ I w := fun w hw => by
    by_cases hJ : (fderiv ℝ p w).det ≤ 0
    · have hδw := hδK w ⟨hw, hJ⟩
      rw [Prod.norm_def, le_max_iff] at hδw
      rcases hδw with h | h
      · simp [hI, ψ.zero_of_le_dist (x := (p w).1) (by simpa [ψ] using h)]
      · simp [hI, ψ.zero_of_le_dist (x := (p w).2) (by simpa [ψ] using h)]
    · exact mul_nonneg (mul_nonneg ψ.nonneg ψ.nonneg) (le_of_not_ge hJ)
  have hzQ : z.1 ∈ Icc s (s + T) ∧ z.2 ∈ Icc t (t + T) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hIz : 0 < I z := by
    have hψ0 : ψ (0 : ℝ) = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)
    simpa [hI, hz, hψ0] using hdet z hz
  refine h0.not_gt (intervalIntegral.integral_pos (by linarith)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => I (x, y)) hIc _ _).continuousOn (fun x hx => ?_) ⟨z.1, hzQ.1, ?_⟩)
  · exact intervalIntegral.integral_nonneg (by linarith)
      fun y hy => hI0 (x, y) ⟨Ioc_subset_Icc_self hx, hy⟩
  · exact intervalIntegral.integral_pos (by linarith) (by fun_prop)
      (fun y hy => hI0 (z.1, y) ⟨hzQ.1, Ioc_subset_Icc_self hy⟩) ⟨z.2, hzQ.2, hIz⟩

end Canon
