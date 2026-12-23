/-
Limits of weak solutions of evolution equations.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limits of weak solutions

Paths which depend linearly on a vector of a dense subspace, with a bound at each time, extend to
all vectors.  The extension keeps weak equations, if the right hand sides converge in mean on
bounded intervals.  A weight which changes slowly and is square integrable gives such bounds.

## Main results

* `MonopoleFloer.exists_slow_weight`: the weight.
* `MonopoleFloer.exists_limit_path`: the extension.
* `MonopoleFloer.isWeak_of_le`: the equation of the limits.
-/

open Filter MeasureTheory Set UniformSpace
open FarTopology.InstantonClosed.Cylinder
open scoped BoundedContinuousFunction ContDiff Interval RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- A weight which changes slowly and is square integrable. -/
theorem exists_slow_weight {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ t, |deriv ρ t| ≤ η * ρ t) ∧ (∀ t, 0 < ρ t) ∧ (∀ t, ρ t ≤ 1) ∧
      Integrable (fun t => ρ t ^ 2) ∧ ∀ t, (ρ t)⁻¹ = 1 + (η * t) ^ 2 := by
  have h0 (t : ℝ) : 0 < 1 + (η * t) ^ 2 := by positivity
  have h1 (t : ℝ) : (1 + (η * t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hc : ContDiff ℝ ∞ fun t : ℝ => (1 + (η * t) ^ 2)⁻¹ :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv fun t => (h0 t).ne'
  refine ⟨fun t => (1 + (η * t) ^ 2)⁻¹, hc, fun t => ?_, fun t => inv_pos.2 (h0 t), h1, ?_,
    fun t => inv_inv _⟩
  · have h2 : HasDerivAt (fun t : ℝ => 1 + (η * t) ^ 2) (2 * (η * t) * η) t := by
      simpa using (((hasDerivAt_id t).const_mul η).fun_pow 2).const_add 1
    rw [(h2.fun_inv (h0 t).ne').deriv, abs_div, abs_neg, abs_of_pos (pow_pos (h0 t) 2),
      div_le_iff₀ (pow_pos (h0 t) 2)]
    have h3 : η * (1 + (η * t) ^ 2)⁻¹ * (1 + (η * t) ^ 2) ^ 2 = η * (1 + (η * t) ^ 2) := by
      rw [sq (1 + (η * t) ^ 2), mul_assoc, inv_mul_cancel_left₀ (h0 t).ne']
    rw [h3, abs_mul, abs_of_pos hη, mul_comm _ η, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    nlinarith [sq_nonneg (|η * t| - 1), sq_abs (η * t)]
  · refine (integrable_inv_one_add_sq.comp_mul_left' hη.ne').mono'
      (hc.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (inv_pos.2 (h0 t)).le (h1 t)

/-- Means over intervals are bounded by weighted square means. -/
theorem exists_integral_uIoc_le {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) (t : ℝ) :
    ∃ D : ℝ, ∀ {d : ℝ → ℝ}, Continuous d → Integrable (fun s => (ρ s * d s) ^ 2) → ∀ {a : ℝ},
      0 ≤ a → ∫ s, (ρ s * d s) ^ 2 ≤ a ^ 2 → ∫ s in Ι 0 t, d s ≤ D * a := by
  refine ⟨√(∫ s in Ι 0 t, (ρ s ^ 2)⁻¹), fun {d} hd hi {a} ha h => ?_⟩
  have h0 (s : ℝ) : (ρ s ^ 2)⁻¹ * (ρ s ^ 2 * d s) = d s :=
    inv_mul_cancel_left₀ (pow_pos (hρ0 s) 2).ne' _
  have h1 (s : ℝ) : (ρ s ^ 2)⁻¹ * (ρ s ^ 2 * d s) ^ 2 = (ρ s * d s) ^ 2 := by
    rw [sq (ρ s ^ 2 * d s), ← mul_assoc, h0]
    ring
  have h2 : Continuous fun s => (ρ s ^ 2)⁻¹ := (hρ.pow 2).inv₀ fun s => (pow_pos (hρ0 s) 2).ne'
  have h3 := DiracSystem.sq_integral_mul_le (ν := volume.restrict (Ι 0 t))
    (h := fun s => (ρ s ^ 2)⁻¹) (f := fun s => ρ s ^ 2 * d s)
      (fun s => (inv_pos.2 (pow_pos (hρ0 s) 2)).le) h2.integrableOn_uIoc
      (by simp only [h0]; exact hd.integrableOn_uIoc) (by simp only [h1]; exact hi.integrableOn)
  simp only [h0, h1] at h3
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun s => (inv_pos.2 (pow_pos (hρ0 s) 2)).le)]
  exact h3.trans (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi
    (ae_of_all _ fun s => sq_nonneg _)).trans h)
      (integral_nonneg fun s => (inv_pos.2 (pow_pos (hρ0 s) 2)).le))

/-- **Limits of paths** which depend linearly on a vector, with a bound at each time. -/
theorem exists_limit_path {D E S : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S] {τ : D →ₗ[ℝ] E} (hτ : DenseRange τ)
    {X : D →ₗ[ℝ] ℝ → S} (hX : ∀ F, Continuous fun t => (X F t : Completion S)) {c : ℝ → ℝ}
    (hc : Continuous c) (hc0 : ∀ t, 0 < c t) (h : ∀ F t, ‖X F t‖ ≤ c t * ‖τ F‖) (z : E) :
    ∃ x : ℝ → Completion S, Continuous x ∧ (∀ t, ‖x t‖ ≤ c t * ‖z‖) ∧
      ∀ F t, ‖(X F t : Completion S) - x t‖ ≤ c t * ‖τ F - z‖ := by
  have hn (F : D) (t : ℝ) : ‖(c t)⁻¹ • (X F t : Completion S)‖ ≤ ‖τ F‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hc0 t).le, inv_mul_le_iff₀ (hc0 t),
      Completion.norm_coe]
    exact h F t
  have hi : Continuous fun t => (c t)⁻¹ := hc.inv₀ fun t => (hc0 t).ne'
  let G : D →ₗ[ℝ] ℝ →ᵇ Completion S :=
    { toFun := fun F => .ofNormedAddCommGroup _ (hi.smul (hX F)) _ (hn F)
      map_add' := fun F F' => by
        ext t
        exact (congrArg (fun v : S => (c t)⁻¹ • (v : Completion S))
          (congrFun (map_add X F F') t)).trans ((congrArg (_ • ·) (Completion.coe_add _ _)).trans
            (smul_add _ _ _))
      map_smul' := fun a F => by
        ext t
        exact (congrArg (fun v : S => (c t)⁻¹ • (v : Completion S))
          (congrFun (map_smul X a F) t)).trans ((congrArg (_ • ·) (Completion.coe_smul _ _)).trans
            (smul_comm _ _ _)) }
  have hG (F : D) : ‖G F‖ ≤ 1 * ‖τ F‖ := by
    rw [one_mul]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) (hn F)
  set L := G.extendOfNorm τ
  have hL (z : E) : ‖L z‖ ≤ ‖z‖ :=
    (LinearMap.norm_extendOfNorm_apply_le hτ 1 hG z).trans_eq (one_mul _)
  have hLG (F : D) (t : ℝ) : (X F t : Completion S) = c t • L (τ F) t := by
    rw [LinearMap.extendOfNorm_eq hτ ⟨1, hG⟩]
    exact (smul_inv_smul₀ (hc0 t).ne' _).symm
  have key (z : E) (t : ℝ) : ‖c t • L z t‖ ≤ c t * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hc0 t).le]
    exact mul_le_mul_of_nonneg_left (((L z).norm_coe_le_norm t).trans (hL z)) (hc0 t).le
  refine ⟨fun t => c t • L z t, hc.smul (L z).continuous, key z, fun F t => ?_⟩
  rw [hLG, ← smul_sub, ← BoundedContinuousFunction.sub_apply, ← map_sub]
  exact key _ t

/-- **Limits of weak solutions**, with right hand sides which converge in mean. -/
theorem isWeak_of_le {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)} {f x : ℕ → ℝ → H}
    {g w : ℝ → H} {a : ℕ → ℝ} {c : ℝ → ℝ} (h : ∀ k, IsWeak i A B (f k) (x k))
    (hf : ∀ k, Continuous (f k)) (hg : Continuous g) (ha : Tendsto a atTop (𝓝 0))
    (hc : Continuous c) (hx : ∀ k t, ‖x k t - w t‖ ≤ c t * a k)
    (hfg : ∀ t, ∃ C, ∀ k, ∫ s in Ι 0 t, ‖f k s - g s‖ ≤ C * a k) : IsWeak i A B g w :=
  fun φ t => by
  have h0 (k : ℕ) : Continuous fun s => ⟪f k s - g s, i φ⟫ :=
    ((hf k).sub hg).inner continuous_const
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop)
    (f := fun k t => ⟪x k t, i φ⟫ - ∫ s in 0..t, ⟪f k s - g s, i φ⟫)
    (f' := fun k t => ⟪g t, i φ⟫ - ⟪x k t, A φ⟫ - ⟪B t (x k t), i φ⟫)
    (g' := fun t => ⟪g t, i φ⟫ - ⟪w t, A φ⟫ - ⟪B t (w t), i φ⟫) ?_ (.of_forall fun q => ?_)
    (.of_forall fun t => ?_)
  · rw [tendstoUniformlyOnFilter_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun q : ℕ × ℝ => c q.2 * a q.1 * (‖A φ‖ + ‖B‖ * ‖i φ‖)) (atTop ×ˢ 𝓝 t)
        (𝓝 0) := by
      have h2 := ((((hc.tendsto t).comp tendsto_snd).mul (ha.comp tendsto_fst)).mul_const
        (‖A φ‖ + ‖B‖ * ‖i φ‖) : Tendsto _ ((atTop : Filter ℕ) ×ˢ 𝓝 t) _)
      simpa using h2
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h1
    have h2 : ⟪g q.2, i φ⟫ - ⟪w q.2, A φ⟫ - ⟪B q.2 (w q.2), i φ⟫ -
        (⟪g q.2, i φ⟫ - ⟪x q.1 q.2, A φ⟫ - ⟪B q.2 (x q.1 q.2), i φ⟫) =
          ⟪x q.1 q.2 - w q.2, A φ⟫ + ⟪B q.2 (x q.1 q.2 - w q.2), i φ⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_left]
      ring
    rw [Real.dist_eq, h2, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx _ _) (norm_nonneg _)))
        ((abs_real_inner_le_norm _ _).trans ?_))
    rw [← mul_assoc, mul_comm _ ‖B‖]
    refine mul_le_mul_of_nonneg_right (((B q.2).le_opNorm _).trans (mul_le_mul
      (B.norm_coe_le_norm _) (hx _ _) (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  · refine ((h q.1 φ q.2).sub (intervalIntegral.integral_hasDerivAt_right
      ((h0 _).intervalIntegrable _ _) ((h0 _).stronglyMeasurableAtFilter _ _)
        (h0 _).continuousAt)).congr_deriv ?_
    rw [inner_sub_left]
    ring
  · obtain ⟨C, hC⟩ := hfg t
    have h1 : Tendsto (fun k => ⟪x k t, i φ⟫) atTop (𝓝 ⟪w t, i φ⟫) := by
      refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => hx k t) ?_)).inner tendsto_const_nhds
      simpa using ha.const_mul (c t)
    have h2 : Tendsto (fun k => ∫ s in 0..t, ⟪f k s - g s, i φ⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => C * a k * ‖i φ‖) (fun k => ?_) (by
        simpa using (ha.const_mul C).mul_const ‖i φ‖)
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
      rw [← integral_mul_const]
      refine integral_mono ((h0 k).norm.integrableOn_uIoc) ((((hf k).sub hg).norm.mul
        continuous_const).integrableOn_uIoc) fun s => abs_real_inner_le_norm _ _
    simpa using h1.sub h2

end MonopoleFloer
