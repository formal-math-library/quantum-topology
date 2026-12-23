/-
Phases over a part of a three-manifold that have small derivatives and are near one in square mean.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.VortexSurface.PhasePath

/-!
# Small phases

A function with values in the circle over a part of a three-manifold is the exponential of a small
function if its derivatives are small in the norm with exponent four and the function is near one in
square mean.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_le_of_frameDeriv`: bounds over a part.
* `SeibergWitten.VortexSurface.exists_phase_of_frameDeriv_le`: the phase.
-/

open Complex Filter Manifold MeasureTheory Set
open FarTopology.InstantonClosed
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

omit [T2Space Y] [ConnectedSpace Y] in
/-- The inequality of Minkowski for the exponent four. -/
private theorem l4Norm_le_add {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {f : Y → E} {g : Y → F} {h : Y → G} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (H : ∀ y, ‖h y‖ ≤ b * ‖f y‖ + c * ‖g y‖) : l4Norm e h ≤ b * l4Norm e f + c * l4Norm e g := by
  have h1 := windowFour_le_add he (f := fun _ => f) (g := fun _ => g) (h := fun _ => h)
    (hf.comp continuous_snd) (hg.comp continuous_snd) (hh.comp continuous_snd) hb hc
      (fun _ => H) 0
  rwa [windowFour_const he hf, windowFour_const he hg, windowFour_const he hh] at h1

omit [T2Space Y] [ConnectedSpace Y] in
/-- The norm with exponent four of a bounded function which is small in mean square. -/
private theorem l4Norm_le_sqrt {E : Type*} [NormedAddCommGroup E] {h : Y → E} (hh : Continuous h)
    {S : ℝ} (hS : ∀ y, ‖h y‖ ≤ S) (hS0 : 0 ≤ S) : l4Norm e h ≤ √(S * meanNorm e h) := by
  have := isFiniteMeasure_frameVolume he
  have h0 : 0 ≤ meanNorm e h := ENNReal.toReal_nonneg
  refine Real.le_sqrt_of_sq_le (le_of_sq_le_sq ?_ (by positivity))
  rw [← pow_mul, l4Norm_pow he hh, mul_pow, meanNorm_sq he hh, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous he (hh.norm.pow 4))
    ((integrable_of_continuous he (hh.norm.pow 2)).const_mul _) fun y => ?_
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS y) 2)
    (sq_nonneg ‖h y‖)
  calc ‖h y‖ ^ 4 = ‖h y‖ ^ 2 * ‖h y‖ ^ 2 := by ring
    _ ≤ _ := h1

/-- **Bounds over a part**: a function with small derivatives in the norm with exponent four that
is small in square mean is small. -/
theorem exists_norm_le_of_frameDeriv {B O : Set Y} (hB : IsClosed B) (hO : IsOpen O) (hBO : B ⊆ O) :
    ∃ C, 0 ≤ C ∧ ∀ {h : Y → ℂ} {w : Y → ℝ} {a b S : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h →
      Continuous w → (∀ y ∈ O, ∀ k, ‖frameDeriv e k h y‖ ≤ w y) → l4Norm e w ≤ a →
      (∀ y, ‖h y‖ ≤ S) → meanNorm e h ≤ b → ∀ y ∈ B, ‖h y‖ ≤ C * (a + b + √(S * b)) := by
  obtain ⟨ψ, -, hψ, hψ1, hψO, hψI, -⟩ := exists_cutoff he hB hO hBO
  obtain ⟨C, hC, H⟩ := exists_norm_le_four (V := ℂ) he finrank_euclideanSpace_fin
  have h1 (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv' he k hψ).continuous.continuousOn
  choose L hL using h1
  obtain ⟨M, hM, hLM⟩ : ∃ M, 0 ≤ M ∧ ∀ k y, ‖frameDeriv e k ψ y‖ ≤ M :=
    ⟨∑ k, |L k|, by positivity, fun k y => (hL k y trivial).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |L k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))⟩
  refine ⟨C * (3 + 3 * M), by positivity, fun {h w a b S} hh hw hhw ha hS hb y hy => ?_⟩
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS y)
  have hb0 : 0 ≤ b := le_trans ENNReal.toReal_nonneg hb
  have ha0 : 0 ≤ a := (l4Norm_nonneg w).trans ha
  have hψh : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => ψ y • h y := hψ.smul hh
  have h2 := H _ hψh y
  have h3 : meanNorm e (fun y => ψ y • h y) ≤ b := by
    refine ((meanNorm_le_mul he hh.continuous zero_le_one fun y => ?_).trans_eq
      (one_mul _)).trans hb
    rw [one_mul, norm_smul, Real.norm_of_nonneg (hψI y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψI y).2
  have h4 (k : Fin 3) : l4Norm e (frameDeriv e k fun y => ψ y • h y) ≤ a + M * √(S * b) := by
    have h5 := l4Norm_le_add he hw hh.continuous (contMDiff_frameDeriv' he k hψh).continuous
      zero_le_one hM fun y => ?_
    · refine h5.trans ?_
      rw [one_mul]
      gcongr
      exact (l4Norm_le_sqrt he hh.continuous hS hS0).trans (Real.sqrt_le_sqrt (by gcongr))
    · rw [frameDeriv_fun_smul e k (hψ.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hψI y).1, one_mul]
        by_cases hy : y ∈ tsupport ψ
        · exact (mul_le_of_le_one_left (norm_nonneg _) (hψI y).2).trans
            ((hhw y (hψO hy) k).trans (le_abs_self _))
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
          positivity
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hLM k y) (norm_nonneg _)
  rw [(eventually_nhdsSet_iff_forall.1 hψ1 y hy).self_of_nhds, one_smul] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => h4 k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  have h6 := Real.sqrt_nonneg (S * b)
  nlinarith

/-- **Small phases**: a function of modulus one with small derivatives in the norm with exponent
four which is near one in square mean is the exponential of a small function. -/
theorem exists_phase_of_frameDeriv_le {B O : Set Y} (hB : IsClosed B) (hO : IsOpen O) (hBO : B ⊆ O)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 8) :
    ∃ ψ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ y, ψ y ∈ Icc (0 : ℝ) 1) ∧ tsupport ψ ⊆ O ∧
      ∃ O' ⊆ O, IsOpen O' ∧ B ⊆ O' ∧ ∀ D : ℝ, ∃ C ρ₀ : ℝ, ∀ {ρ : ℝ} {g : Y → ℂ} {w : Y → ℝ},
      ρ₀ ≤ ρ →
      (∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1 ∧ ∀ k, ‖frameDeriv e k g y‖ ≤ w y) →
      Continuous w → l4Norm e w ≤ D * ρ ^ (τ - 1 / 2) →
      meanNorm e (fun y => ψ y • (g y - 1)) ≤ D * ρ ^ (-2 / 3 : ℝ) →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, |f y| ≤ C * ρ ^ (τ - 1 / 2)) ∧
        ∀ y ∈ O', g y = exp (f y * I) := by
  obtain ⟨O₁, hO₁, hBO₁, hO₁O⟩ := normal_exists_closure_subset hB hO hBO
  obtain ⟨O₂, hO₂, hBO₂, hO₂₁⟩ := normal_exists_closure_subset hB hO₁ hBO₁
  obtain ⟨O₃, hO₃, hBO₃, hO₃₂⟩ := normal_exists_closure_subset hB hO₂ hBO₂
  obtain ⟨O₄, hO₄, hBO₄, hO₄₃⟩ := normal_exists_closure_subset hB hO₃ hBO₃
  obtain ⟨O₅, hO₅, hBO₅, hO₅₄⟩ := normal_exists_closure_subset hB hO₄ hBO₄
  obtain ⟨ψ, -, hψ, hψ1, hψO, hψI, -⟩ := exists_cutoff he isClosed_closure hO hO₁O
  obtain ⟨ψ₁, -, hψ₁, hψ₁1, hψ₁O, hψ₁I, -⟩ := exists_cutoff he isClosed_closure hO₂ hO₃₂
  obtain ⟨ψ₂, -, hψ₂, hψ₂1, hψ₂O, hψ₂I, -⟩ := exists_cutoff he isClosed_closure hO₄ hO₅₄
  obtain ⟨C₁, hC₁, H₁⟩ := exists_norm_le_of_frameDeriv he isClosed_closure hO₁ hO₂₁
  obtain ⟨C₂, hC₂, H₂⟩ := exists_norm_le_of_frameDeriv he isClosed_closure hO₃ hO₄₃
  have hO₂O : O₂ ⊆ O := subset_closure.trans (hO₂₁.trans (subset_closure.trans hO₁O))
  have hO₄O : O₄ ⊆ O := subset_closure.trans (hO₄₃.trans (subset_closure.trans (hO₃₂.trans hO₂O)))
  have h45 : O₅ ⊆ O := subset_closure.trans (hO₅₄.trans hO₄O)
  refine ⟨ψ, hψ, hψI, hψO, O₅, h45, hO₅, hBO₅, fun D => ?_⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = C₁ * (4 * |D| + 1) := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = C₂ * (3 * |D| + M₁) := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; positivity
  have hM₂0 : 0 ≤ M₂ := by rw [hM₂]; positivity
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 (((tendsto_rpow_neg_atTop
    (by linarith : 0 < 1 / 2 - τ)).const_mul M₂).eventually_le_const
      (by norm_num : M₂ * 0 < 1 / 2))
  refine ⟨2 * M₂, max 1 ρ₀, fun {ρ g w} hρ hg hw ha hb => ?_⟩
  obtain ⟨hρ1, hρ₀'⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hsmall := hρ₀ ρ hρ₀'
  rw [neg_sub] at hsmall
  have hD : D ≤ |D| := le_abs_self D
  have hpow {a b : ℝ} (h : a ≤ b) : ρ ^ a ≤ ρ ^ b := Real.rpow_le_rpow_of_exponent_le hρ1 h
  -- the first bound
  have hgs {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hχO : tsupport χ ⊆ O) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => χ y • (g y - 1) :=
    contMDiff_of_tsupport fun y hy =>
      (hχ y).smul ((hg y (hχO (tsupport_smul_subset_left _ _ hy))).1.sub contMDiffAt_const)
  have hgd {χ : Y → ℝ} {y : Y} (hy : y ∈ O) (h : χ =ᶠ[𝓝 y] fun _ => 1) (k : Fin 3) :
      ‖frameDeriv e k (fun y => χ y • (g y - 1)) y‖ ≤ w y := by
    have h3 : (fun y => χ y • (g y - 1)) =ᶠ[𝓝 y] fun y => g y + -1 := h.mono fun p hp => by
      simp only [hp, one_smul, sub_eq_add_neg]
    rw [frameDeriv_eq_of_eventuallyEq h3, frameDeriv_fun_add e k
      ((hg y hy).1.mdifferentiableAt (by simp)) mdifferentiableAt_const, frameDeriv_fun_const,
      add_zero]
    exact (hg y hy).2.2 k
  have hone {χ : Y → ℝ} {A : Set Y} (h : ∀ᶠ y in 𝓝ˢ (closure A), χ y = 1) {y : Y} (hy : y ∈ A) :
      χ =ᶠ[𝓝 y] fun _ => 1 := eventually_nhdsSet_iff_forall.1 h y (subset_closure hy)
  have h₁ (y : Y) (hy : y ∈ closure O₂) : ‖g y - 1‖ ≤ M₁ * ρ ^ (-1 / 3 : ℝ) := by
    have h3 := H₁ (S := 2) (hgs hψ hψO) hw
      (fun y hy => hgd (hO₁O (subset_closure hy)) (hone hψ1 hy)) ha (fun y => ?_) hb y hy
    · rw [(hone hψ1 (hO₂₁ hy)).self_of_nhds, one_smul] at h3
      refine h3.trans ?_
      rw [hM₁, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      have h4 : √(2 * (D * ρ ^ (-2 / 3 : ℝ))) ≤ (2 * |D| + 1) * ρ ^ (-1 / 3 : ℝ) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h5 : (ρ ^ (-1 / 3 : ℝ)) ^ 2 = ρ ^ (-2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
          norm_num
        rw [mul_pow, h5, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg D]) (by positivity)
      have h5 := mul_le_mul hD (hpow (by linarith : τ - 1 / 2 ≤ -1 / 3)) (by positivity)
        (abs_nonneg D)
      have h6 := mul_le_mul hD (hpow (by norm_num : (-2 / 3 : ℝ) ≤ -1 / 3)) (by positivity)
        (abs_nonneg D)
      linarith
    · by_cases hy : y ∈ tsupport ψ
      · rw [norm_smul, Real.norm_of_nonneg (hψI y).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hψI y).2).trans ((norm_sub_le _ _).trans ?_)
        rw [(hg y (hψO hy)).2.1, norm_one]
        norm_num
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
        exact zero_le_two
  have h₂ (y : Y) (hy : y ∈ closure O₄) : ‖g y - 1‖ ≤ M₂ * ρ ^ (τ - 1 / 2) := by
    have hψ₁n (y : Y) : ‖ψ₁ y • (g y - 1)‖ ≤ ‖ψ y • (g y - 1)‖ ∧
        ‖ψ₁ y • (g y - 1)‖ ≤ M₁ * ρ ^ (-1 / 3 : ℝ) := by
      by_cases hy : y ∈ tsupport ψ₁
      · have h3 : ‖ψ₁ y • (g y - 1)‖ ≤ ‖g y - 1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hψ₁I y).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ₁I y).2
        rw [(hone hψ1 (hO₂₁ (subset_closure (hψ₁O hy)))).self_of_nhds, one_smul]
        exact ⟨h3, h3.trans (h₁ y (subset_closure (hψ₁O hy)))⟩
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
        exact ⟨norm_nonneg _, by positivity⟩
    have h3 := H₂ (hgs hψ₁ (hψ₁O.trans hO₂O)) hw
      (fun y hy => hgd (hO₂O (hO₃₂ (subset_closure hy))) (hone hψ₁1 hy)) ha (fun y => (hψ₁n y).2)
      (((meanNorm_le_mul he (hgs hψ hψO).continuous zero_le_one fun y =>
        (hψ₁n y).1.trans_eq (one_mul _).symm).trans_eq (one_mul _)).trans hb) y hy
    rw [(hone hψ₁1 (hO₄₃ hy)).self_of_nhds, one_smul] at h3
    refine h3.trans ?_
    rw [hM₂, mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have h4 : √(M₁ * ρ ^ (-1 / 3 : ℝ) * (D * ρ ^ (-2 / 3 : ℝ))) ≤
        (M₁ + |D|) * ρ ^ (-1 / 2 : ℝ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h5 : (ρ ^ (-1 / 2 : ℝ)) ^ 2 = ρ ^ (-1 / 3 : ℝ) * ρ ^ (-2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0]
        norm_num
      rw [mul_pow, h5, mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg D]) (by positivity)
    have h5 := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ ρ ^ (τ - 1 / 2))
    have h6 := mul_le_mul hD (hpow (by linarith : (-2 / 3 : ℝ) ≤ τ - 1 / 2)) (by positivity)
      (abs_nonneg D)
    have h7 := mul_le_mul_of_nonneg_left (hpow (by linarith : (-1 / 2 : ℝ) ≤ τ - 1 / 2))
      (by positivity : 0 ≤ M₁ + |D|)
    linarith
  -- the phase
  have h₃ (y : Y) (hy : y ∈ O₄) : ‖g y - 1‖ ≤ 1 / 2 := (h₂ y (subset_closure hy)).trans hsmall
  refine ⟨fun y => ψ₂ y • (log (g y)).im, contMDiff_of_tsupport fun y hy => (hψ₂ y).smul ?_,
    fun y => ?_, fun y hy => ?_⟩
  · replace hy := tsupport_smul_subset_left _ _ hy
    have h4 : g y ∈ slitPlane := by
      have h5 := mem_slitPlane_of_norm_lt_one ((h₃ y (hψ₂O hy)).trans_lt (by norm_num))
      rwa [add_sub_cancel] at h5
    exact imCLM.contMDiff.contMDiffAt.comp y
      (((contDiffAt_log h4).restrict_scalars ℝ).contMDiffAt.comp y (hg y (hO₄O (hψ₂O hy))).1)
  · by_cases hy : y ∈ tsupport ψ₂
    · have h4 := norm_log_one_add_half_le_self (h₃ y (hψ₂O hy))
      rw [add_sub_cancel] at h4
      have h5 := (abs_im_le_norm (log (g y))).trans h4
      have h6 := h₂ y (subset_closure (hψ₂O hy))
      dsimp only
      rw [smul_eq_mul, abs_mul, abs_of_nonneg (hψ₂I y).1]
      have h7 : 0 ≤ M₂ * ρ ^ (τ - 1 / 2) := by positivity
      exact (mul_le_of_le_one_left (abs_nonneg _) (hψ₂I y).2).trans (by linarith)
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, abs_zero]
      positivity
  · dsimp only
    rw [(hone hψ₂1 hy).self_of_nhds, one_smul, log_im]
    have h4 := norm_mul_exp_arg_mul_I (g y)
    rw [(hg y (h45 hy)).2.1, ofReal_one, one_mul] at h4
    exact h4.symm

end SeibergWitten.VortexSurface
