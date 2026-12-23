/-
First lemmas: locality of the Beltrami equation.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Locality of the Beltrami equation: first lemmas

## Main results

* `MeasurableRiemann.differentiableOn_symm_trans`: equal coefficients give a holomorphic
  transition map.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {F G : ℂ ≃ₜ ℂ} {μ ν p r : ℂ → ℂ} {U : Set ℂ}

/-- The smoothed coefficient at a point depends only on the coefficient nearby. -/
theorem mollifyCutoff_eq_of_ae_eq {n : ℕ} {z : ℂ} (h : ∀ᵐ w, w ∈ U → μ w = ν w)
    (hz : closedBall z (smoothingBump n).rOut ⊆ U) :
    mollifyCutoff n μ z = mollifyCutoff n ν z := by
  simp only [mollifyCutoff]
  congr 1
  rw [convolution_def, convolution_def]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae h]
    with t ht
  by_cases hs : t ∈ ball (0 : ℂ) (smoothingBump n).rOut
  · rw [ht (hz (mem_closedBall.2 (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (mem_ball_zero_iff.1 hs).le)))]
  · have : (smoothingBump n).normed volume t = 0 := by
      rw [← notMem_support, (smoothingBump n).support_normed_eq]
      exact hs
    simp [this]

/-- Two smooth maps with one coefficient at a point differ there by a holomorphic map. -/
private theorem wirtingerBar_comp_symm_eq_zero (h₁ : k < 1) {e g : ℂ ≃ₜ ℂ}
    (he : IsNormalised k e) (hg : IsNormalised k g) {z m : ℂ} (hm : ‖m‖ ≤ k)
    (hez : wirtingerBar e z = m * wirtinger e z) (hgz : wirtingerBar g z = m * wirtinger g z) :
    wirtingerBar ((g : ℂ → ℂ) ∘ e.symm) (e z) = 0 := by
  have hC : ContDiff ℝ 1 ((g : ℂ → ℂ) ∘ e.symm) := hg.contDiff.comp (he.symm h₁).contDiff
  have hid : ((g : ℂ → ℂ) ∘ e.symm) ∘ e = g := funext fun x => by
    show g (e.symm (e x)) = g x
    rw [e.symm_apply_apply]
  obtain ⟨c1, c2⟩ := wirtinger_comp (f := (g : ℂ → ℂ) ∘ e.symm) (g := e) (z := z)
    (hC.differentiable one_ne_zero _) (he.contDiff.differentiable one_ne_zero _)
  rw [hid, hez] at c1 c2
  rw [hgz, c1, map_mul] at c2
  set B := wirtingerBar ((g : ℂ → ℂ) ∘ e.symm) (e z)
  have hB : B * conj (wirtinger e z) * (1 - m * conj m) = 0 := by linear_combination -c2
  have hne : (1 : ℂ) - m * conj m ≠ 0 := fun h => by
    rw [mul_conj, sub_eq_zero] at h
    have h' : normSq m = 1 := by exact_mod_cast h.symm
    rw [normSq_eq_norm_sq] at h'
    nlinarith [norm_nonneg m]
  simpa [hne, he.wirtinger_ne_zero z] using hB

/-- **Locality.**  Where the coefficients of two normalised solutions agree almost everywhere, the
transition map is holomorphic. -/
theorem differentiableOn_symm_trans (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z, ‖ν z‖ ≤ k)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (G0 : G 0 = 0) (G1 : G 1 = 1) (hG : HasWeakWirtinger G r fun z => ν z * r z)
    (hU : IsOpen U) (heq : ∀ᵐ z, z ∈ U → μ z = ν z) :
    DifferentiableOn ℂ (fun w => G (F.symm w)) (F '' U) := by
  have hlμ := locallyIntegrable_of_ae_bound hμm hμb
  have hlν := locallyIntegrable_of_ae_bound hνm hνb
  choose e he hes heb using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hlμ n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (norm_mollifyCutoff_le hμb n)
  choose g hg hgs hgb using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hlν n)
    (hasCompactSupport_mollifyCutoff (g := ν) n) (norm_mollifyCutoff_le hνb n)
  obtain ⟨σ, hσ, hue⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff hlμ n).continuous) (norm_mollifyCutoff_le hμb) hμm hμb
    (ae_tendsto_mollifyCutoff hlμ) he hes heb F0 F1 hF (ae_of_all _ fun z => rfl)
  obtain ⟨τ, hτ, hug⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff hlν (σ n)).continuous)
    (fun n => norm_mollifyCutoff_le hνb (σ n)) hνm hνb
    ((ae_tendsto_mollifyCutoff hlν).mono fun z hz => hz.comp hσ.tendsto_atTop)
    (e := fun n => g (σ n)) (fun n => hg _) (fun n => hgs _) (fun n => hgb _) G0 G1 hG
    (ae_of_all _ fun z => rfl)
  set i := fun n => σ (τ n)
  rintro _ ⟨z₀, hz₀, rfl⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, 4 * δ < ε := ⟨ε / 5, by positivity, by linarith⟩
  obtain ⟨t, ht, htδ⟩ := Metric.continuousAt_iff.1
    (F.symm.continuous.continuousAt (x := F z₀)) δ hδ
  simp only [F.symm_apply_apply] at htδ
  set R := ‖F z₀‖ + t
  set S := ‖z₀‖ + 2 * δ
  have hball : ∀ w ∈ ball (F z₀) t, w ∈ closedBall (0 : ℂ) R := fun w hw => by
    have := norm_le_norm_add_norm_sub' w (F z₀)
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    exact this.trans (add_le_add le_rfl hw.le)
  have hclose : ∀ᶠ n in atTop, ∀ w ∈ ball (F z₀) t, dist ((e (i n)).symm w) z₀ < 2 * δ := by
    filter_upwards [hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hue R).2 δ hδ)]
      with n hn w hw
    have h1 := hn w (hball w hw)
    rw [dist_comm] at h1
    exact (dist_triangle _ (F.symm w) _).trans_lt
        ((add_lt_add h1 (htδ hw)).trans_eq (two_mul _).symm)
  have hrad : ∀ᶠ n in atTop, (smoothingBump (i n)).rOut < δ := by
    refine (hσ.comp hτ).tendsto_atTop.eventually
      (p := fun n => (smoothingBump n).rOut < δ) ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / δ)] with n hn
    show 2 / ((n : ℝ) + 2) < δ
    rw [div_lt_iff₀ hδ] at hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hhol : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun w => g (i n) ((e (i n)).symm w)) (ball (F z₀) t) := by
    filter_upwards [hclose, hrad] with n hn hr w hw
    have hm : mollifyCutoff (i n) μ ((e (i n)).symm w) =
        mollifyCutoff (i n) ν ((e (i n)).symm w) :=
      mollifyCutoff_eq_of_ae_eq heq fun x hx => hεU (mem_ball.2
        ((dist_triangle _ ((e (i n)).symm w) _).trans_lt
          (by linarith [mem_closedBall.1 hx, hn w hw])))
    have h0 := wirtingerBar_comp_symm_eq_zero h₁ (he (i n)) (hg (i n))
      (norm_mollifyCutoff_le hμb (i n) _) (heb (i n) ((e (i n)).symm w))
      (by rw [hgb (i n) ((e (i n)).symm w), hm])
    rw [(e (i n)).apply_symm_apply] at h0
    exact (differentiableAt_of_wirtingerBar_eq_zero
      (((hg (i n)).contDiff.comp ((he (i n)).symm h₁).contDiff).differentiable one_ne_zero w)
      h0).differentiableWithinAt
  have hlim : TendstoUniformlyOn (fun n w => g (i n) ((e (i n)).symm w))
      (fun w => G (F.symm w)) atTop (ball (F z₀) t) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    obtain ⟨ρ, hρ, hρG⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : ℂ) S).uniformContinuousOn_of_continuous
        G.continuous.continuousOn) (η / 2) (half_pos hη)
    filter_upwards [hclose, Metric.tendstoUniformlyOn_iff.1 (hug S).1 (η / 2) (half_pos hη),
      hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hue R).2 ρ hρ)]
      with n hn hgn hen w hw
    have hmem : ∀ x : ℂ, dist x z₀ < 2 * δ → x ∈ closedBall (0 : ℂ) S := fun x hx => by
      rw [mem_closedBall_zero_iff]
      rw [dist_eq_norm] at hx
      exact (norm_le_norm_add_norm_sub' x z₀).trans (add_le_add le_rfl hx.le)
    have h1 := hρG _ (hmem _ ((htδ hw).trans (lt_mul_of_one_lt_left hδ one_lt_two))) _
        (hmem _ (hn w hw))
      (hen w (hball w hw))
    have h2 : dist (G ((e (i n)).symm w)) (g (i n) ((e (i n)).symm w)) < η / 2 :=
      hgn _ (hmem _ (hn w hw))
    exact (dist_triangle _ (G ((e (i n)).symm w)) _).trans_lt (by linarith)
  exact ((hlim.tendstoLocallyUniformlyOn).differentiableOn hhol isOpen_ball).differentiableAt
    (ball_mem_nhds _ ht)

end MeasurableRiemann
