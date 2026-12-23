/-
The energy of solutions in a tube whose flow has a shear.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Family
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Energy
import Canon.Lemmas.SeibergWitten.VortexLine.TubeRestrict

/-!
# The energy in a tube with a shear

For a solution in a tube with the linear flow `c z̄` the electric field and the derivative of the
section along the line are small in the mean, if the section is nearly parallel at some distance
from the orbit and the solution is periodic, or `c = 0`.

## Main definition

* `SeibergWitten.VortexLine.IsParallelNear`: the section is nearly parallel on an annulus.

## Main result

* `SeibergWitten.VortexLine.exists_energy_function`: **the energy estimate.**
-/

open Complex Set Metric MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- The section is nearly parallel on the annulus between the radii `R` and `2 R`. -/
def IsParallelNear (κ K ρ R θ : ℝ) (α : ℂ → ℂ) : Prop :=
  ∀ z, R ≤ ‖z‖ → ‖z‖ < 2 * R → (1 + K + 2 * κ) * (1 - ‖α z‖ ^ 2 + K / ρ ^ 2) ≤ θ ^ 2

variable {κ K ρ c B R θ t : ℝ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {z : ℂ}

/-- The derivative of the density. -/
theorem hasDerivAt_shearDensity (hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => q p.1 p.2)
    (hα : ContDiff ℝ ∞ fun p : ℝ × ℂ => α p.1 p.2) (hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.1 p.2) :
    HasDerivAt (fun t => shearDensity c (q t) (α t) (b t) z) (shearDensityDeriv c (q t) (α t) (b t)
      (fun w => deriv (fun t' => q t' w) t) (fun w => deriv (fun t' => α t' w) t)
      (fun w => deriv (fun t' => b t' w) t) z) t := by
  have hd {x : ℝ → ℂ → ℂ} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) :
      HasDerivAt (fun t' => x t' z) (deriv (fun t' => x t' z) t) t :=
    (hasDerivAt_time hx t z).differentiableAt.hasDerivAt
  have hc {x : ℝ → ℂ → ℂ} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) :
      HasDerivAt (fun t' => conj (x t' z)) (conj (deriv (fun t' => x t' z) t)) t :=
    conjCLE.hasFDerivAt.comp_hasDerivAt t (hd hx)
  have h1 := (((hasDerivAt_wirtinger hα t z).2.const_mul 2).sub (((hd hq).const_mul I).mul (hd hα)))
  have h2 := (((hc hb).const_mul I).neg.add ((hc hα).const_mul (c * z / 2 : ℂ))).mul h1
  have h3 := reCLM.hasFDerivAt.comp_hasDerivAt t h2
  have h4 := imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_wirtinger hq t z).1
  refine (h3.add ((h4.const_mul 2).const_mul (c / 4 * (z ^ 2).re))).congr_deriv ?_
  simp only [shearDensityDeriv, dbar, reCLM_apply, imCLM_apply]
  congr 2
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  ring

/-- The integrals of the density. -/
theorem hasDerivAt_integral_shearDensity (hR : 0 < R)
    (hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => q p.1 p.2)
    (hα : ContDiff ℝ ∞ fun p : ℝ × ℂ => α p.1 p.2) (hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.1 p.2) :
    HasDerivAt (fun t => ∫ z, discCutoff R z * shearDensity c (q t) (α t) (b t) z)
      (∫ z, discCutoff R z * shearDensityDeriv c (q t) (α t) (b t)
        (fun w => deriv (fun t' => q t' w) t) (fun w => deriv (fun t' => α t' w) t)
        (fun w => deriv (fun t' => b t' w) t) z) t := by
  have hc {x : ℝ → ℂ → ℂ} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) :
      ContDiff ℝ ∞ fun p : ℝ × ℂ => conj (x p.1 p.2) := conjCLE.contDiff.comp hx
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 := contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => dbar (q p.1) (α p.1) p.2 :=
    (contDiff_const.mul (contDiff_wirtinger_family hα).2).sub ((contDiff_const.mul hq).mul hα)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => discCutoff R p.2 *
      shearDensity c (q p.1) (α p.1) (b p.1) p.2 :=
    ((contDiff_discCutoff R).comp hz).mul ((reCLM.contDiff.comp (((contDiff_const.mul
      (hc hb)).neg.add (((contDiff_const.mul hz).div_const 2).mul (hc hα))).mul h1)).add
        ((contDiff_const.mul (reCLM.contDiff.comp (hz.pow 2))).mul (contDiff_const.mul
          (imCLM.contDiff.comp (contDiff_wirtinger_family hq).1))))
  have h3 := hasDerivAt_integral (R := 2 * R) h2 (fun t z hz => by
    rw [discCutoff_eq_zero hR (by linarith), zero_mul]) t
  refine h3.congr_deriv (integral_congr_ae (.of_forall fun z => ?_))
  exact ((hasDerivAt_shearDensity hq hα hb).const_mul (discCutoff R z)).deriv

/-- The slices of a solution in a tube with the shear `c`. -/
theorem IsTubeSolution.isShearSlice (hκ : 0 < κ) (hK : 0 ≤ K) (hρ : 1 ≤ ρ) (hθ : θ ≤ 1)
    (hρθ : (K + 1) * (2 + 6 * κ) ≤ θ * ρ) (hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => s p.1 p.2)
    (hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => q p.1 p.2) (hα : ContDiff ℝ ∞ fun p : ℝ × ℂ => α p.1 p.2)
    (hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.1 p.2)
    (h : IsTubeSolution κ K ρ (2 * R) (fun _ => 0) (fun _ => c) s q α b)
    (hfar : IsParallelNear κ K ρ R θ (α t)) :
    IsShearSlice κ c ρ R (2 + K + 3 * κ) θ (timePart c (s t) (q t)) (q t) (α t) (b t)
      (fun w => deriv (fun t' => q t' w) t) (fun w => deriv (fun t' => α t' w) t)
      (fun w => deriv (fun t' => b t' w) t) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hθ0 : 0 < θ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hρθ) hρ0.le
  have h1 : K / ρ ^ 2 ≤ K / ρ := div_le_div_of_nonneg_left hK hρ0 (le_self_pow₀ hρ two_ne_zero)
  have h2 : (2 + 6 * κ) * (K / ρ) ≤ θ := by
    rw [mul_div_assoc', div_le_iff₀ hρ0]
    nlinarith
  have h3 : 0 ≤ K / ρ := by positivity
  have h3' : 0 ≤ K / ρ ^ 2 := by positivity
  have h4 : K / ρ ≤ 1 / 2 := by nlinarith
  have hu {z : ℂ} (hz : ‖z‖ < 2 * R) : 0 ≤ 1 - ‖α t z‖ ^ 2 + K / ρ ^ 2 := by
    linarith [h.norm_first_sq_le t z hz]
  have hu' (z : ℂ) : 1 - ‖α t z‖ ^ 2 + K / ρ ^ 2 ≤ 2 := by linarith [sq_nonneg ‖α t z‖]
  have hb2 {z : ℂ} (hz : ‖z‖ < 2 * R) : ‖b t z‖ ^ 2 ≤ K * 2 :=
    (h.norm_second_sq_le t z hz).trans (mul_le_mul_of_nonneg_left (hu' z) hK)
  have hbρ {z : ℂ} (hz : ‖z‖ < 2 * R) : ‖b t z‖ ^ 2 / ρ ^ 2 ≤ 2 * (K / ρ) := by
    refine (div_le_div_of_nonneg_right (hb2 hz) (by positivity)).trans ?_
    linarith [(mul_div_right_comm K 2 (ρ ^ 2) : _ = _)]
  have hle {x : ℝ} (hx : x ^ 2 ≤ K * 2) : x ≤ 2 + K + 3 * κ :=
    le_of_sq_le_sq (hx.trans (by nlinarith)) (by positivity)
  have hF (z : ℂ) (hz : ‖z‖ < 2 * R) := h.curvature_plane t z hz
  exact {
    contDiff_line := (contDiff_slice hs t).sub (contDiff_const.mul
      (reCLM.contDiff.comp ((contDiff_slice hq t).mul contDiff_id)))
    contDiff_connection := contDiff_slice hq t
    contDiff_first := contDiff_slice hα t
    contDiff_second := contDiff_slice hb t
    contDiff_connection' := contDiff_slice (x := fun t z => deriv (fun t' => q t' z) t)
      (contDiff_deriv hq) t
    contDiff_first' := contDiff_slice (x := fun t z => deriv (fun t' => α t' z) t)
      (contDiff_deriv hα) t
    contDiff_second' := contDiff_slice (x := fun t z => deriv (fun t' => b t' z) t)
      (contDiff_deriv hb) t
    electricField_eq z hz := h.electricField_eq hz
    curvature_eq z hz := hF z hz
    timeDerivative_first z hz := (h.timeDerivative_eq hz).1
    timeDerivative_second z hz := (h.timeDerivative_eq hz).2
    norm_first_le z hz := by
      refine ⟨le_of_sq_le_sq ((h.norm_first_sq_le t z hz).trans ?_) (by positivity),
        hle ((h.norm_del_first_sq_le t z hz).trans (mul_le_mul_of_nonneg_left (hu' z) hK))⟩
      nlinarith
    norm_second_le z hz := by
      have h5 := h.norm_second_deriv_le t z hz
      exact ⟨hle (hb2 hz), by linarith [h5.1], by linarith [h5.2]⟩
    abs_curvature_le z hz := by
      have h5 := hbρ hz
      have h6 : 0 ≤ ‖b t z‖ ^ 2 / ρ ^ 2 := by positivity
      have h7 := hu hz
      have h8 := hu' z
      rw [hF z hz, abs_mul, abs_of_pos hκ]
      have h9 : |1 - ‖α t z‖ ^ 2 + ‖b t z‖ ^ 2 / ρ ^ 2| ≤ 3 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    norm_dbar_le z hz := (h.norm_dbar_first_le t z hz).trans (by nlinarith)
    norm_sq_div_le z hz := (hbρ hz).trans (by nlinarith)
    norm_far_le z hz hz' := by
      have h5 := hfar z hz hz'
      have h6 := hu hz'
      have h7 : K * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2) ≤ θ ^ 2 := by nlinarith
      refine ⟨le_of_sq_le_sq ((h.norm_second_sq_le t z hz').trans h7) hθ0.le,
        le_of_sq_le_sq ((h.norm_del_first_sq_le t z hz').trans h7) hθ0.le, ?_⟩
      have h8 := hbρ hz'
      have h9 : 0 ≤ ‖b t z‖ ^ 2 / ρ ^ 2 := by positivity
      have h10 : 2 * κ * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2) ≤ θ := by nlinarith
      rw [hF z hz', abs_le]
      constructor <;> nlinarith }

/-- The first part of the density is small. -/
theorem IsShearSlice.abs_shearDensity_sub_le {S : ℂ → ℝ} {q α b q' α' b' : ℂ → ℂ}
    (h : IsShearSlice κ c ρ R B θ S q α b q' α' b') (hc : 0 ≤ c) (hR : 1 ≤ R) (hB : 1 ≤ B) {z : ℂ}
    (hz : ‖z‖ < 2 * R) :
    |shearDensity c q α b z - c / 4 * (z ^ 2).re * (2 * (wirtinger q z).im)| ≤
      (1 + c) * B * R * θ := by
  have hθ0 := h.nonneg hR
  rw [shearDensity, add_sub_cancel_right]
  refine (abs_re_le_norm _).trans ?_
  have h1 : ‖-(I * conj (b z)) + c * z / 2 * conj (α z)‖ ≤ (1 + c) * B * R := by
    have h2 : ‖(c * z / 2 : ℂ)‖ ≤ c * R := by
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hc, norm_ofNat]
      nlinarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_I, norm_conj, one_mul, norm_mul, norm_conj]
    have h3 := mul_le_mul h2 (h.norm_first_le z hz).1 (norm_nonneg _) (by positivity)
    have h4 := (h.norm_second_le z hz).1
    nlinarith
  rw [norm_mul]
  exact mul_le_mul h1 (h.norm_dbar_le z hz) (norm_nonneg _) (by positivity)

/-- The density of a slice is continuous. -/
theorem IsShearSlice.continuous_shearDensity {S : ℂ → ℝ} {q α b q' α' b' : ℂ → ℂ}
    (h : IsShearSlice κ c ρ R B θ S q α b q' α' b') : Continuous (shearDensity c q α b) := by
  have h1 : Continuous (dbar q α) :=
    (continuous_const.mul (contDiff_wirtinger h.contDiff_first).2.continuous).sub
      ((continuous_const.mul h.contDiff_connection.continuous).mul h.contDiff_first.continuous)
  have h2 := h.contDiff_first.continuous
  have h3 := h.contDiff_second.continuous
  have h4 := (contDiff_wirtinger h.contDiff_connection).1.continuous
  unfold shearDensity
  generalize dbar q α = D at h1 ⊢
  generalize wirtinger q = D' at h4 ⊢
  fun_prop

/-- The integral of the density hardly changes in a period. -/
theorem IsShearSlice.abs_integral_shearDensity_sub_le {S S' : ℂ → ℝ}
    {q α b q' α' b' q₁ α₁ b₁ q₁' α₁' b₁' : ℂ → ℂ}
    (h : IsShearSlice κ c ρ R B θ S q α b q' α' b')
    (h₁ : IsShearSlice κ c ρ R B θ S' q₁ α₁ b₁ q₁' α₁' b₁') (hc : 0 ≤ c) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hF : ∀ z, ‖z‖ < 2 * R → c * (2 * (wirtinger q₁ z).im) = c * (2 * (wirtinger q z).im)) :
    |(∫ z, discCutoff R z * shearDensity c q₁ α₁ b₁ z) -
      ∫ z, discCutoff R z * shearDensity c q α b z| ≤ 8 * Real.pi * (1 + c) * B * (R ^ 4 * θ) := by
  have hθ0 := h.nonneg hR
  refine (abs_integral_discCutoff_sub_le (one_pos.trans_le hR) (δ := 2 * ((1 + c) * B * R * θ))
    h₁.continuous_shearDensity.continuousOn h.continuous_shearDensity.continuousOn
    fun z hz => ?_).trans ?_
  · rw [mem_ball_zero_iff] at hz
    have h2 := abs_le.1 (h.abs_shearDensity_sub_le hc hR hB hz)
    have h3 := abs_le.1 (h₁.abs_shearDensity_sub_le hc hR hB hz)
    have h4 := congrArg (· * ((z ^ 2).re / 4)) (hF z hz)
    beta_reduce at h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h2 : R ^ 3 * θ ≤ R ^ 4 * θ := by
      gcongr
      norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * Real.pi * (1 + c) * B)
    linarith

/-- **The energy estimate**: the electric field and the derivative of the section along the line are
bounded by the derivative of a function that hardly increases. -/
theorem exists_energy_function (hκ : 0 < κ) (hc : 0 ≤ c) (K : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ R θ : ℝ) (s : ℝ → ℂ → ℝ) (q α b : ℝ → ℂ → ℂ), 1 ≤ ρ → 1 ≤ R → θ ≤ 1 →
      (K + 1) * (2 + 6 * κ) ≤ θ * ρ →
      IsTubeSolution κ K ρ (4 * R) (fun _ => 0) (fun _ => c) s q α b →
      ∃ Ψ Ψ' : ℝ → ℝ, (∀ t, HasDerivAt Ψ (Ψ' t) t) ∧ (∀ t, IsParallelNear κ K ρ R θ (α t) →
        ∫ z, discCutoff R z * ‖2 * κ * conj (α t z) * b t z +
            I * c * conj z * (2 * (wirtinger (q t) z).im : ℝ)‖ ^ 2 ≤ Ψ' t ∧
          ∫ z, discCutoff R z * (2 * κ *
            ‖I * del (q t) (b t) z + along (q t) (α t) (c * conj z) z‖ ^ 2) ≤ Ψ' t) ∧
        ∀ t t', t ≤ t' → IsParallelNear κ K ρ R θ (α t) → IsParallelNear κ K ρ R θ (α t') →
          (c = 0 ∨ ∀ z, ‖z‖ < 2 * R → ‖α t' z‖ = ‖α t z‖ ∧ ‖b t' z‖ = ‖b t z‖) →
            Ψ t' - Ψ t ≤ C * (1 + (t' - t)) * (R ^ 4 * θ) := by
  obtain hK | hK := lt_or_ge K 0
  · refine ⟨0, le_rfl, fun ρ R θ s q α b hρ hR _ _ h => ?_⟩
    have h1 := (norm_nonneg _).trans (h.norm_dbar_first_le 0 0 (by rw [norm_zero]; linarith))
    exact absurd (nonneg_of_mul_nonneg_left h1 (inv_pos.2 (one_pos.trans_le hρ))) hK.not_ge
  set B := 2 + K + 3 * κ
  have hB : 1 ≤ B := by linarith
  obtain ⟨C, hC, hE⟩ := exists_integral_electricField_le hκ.le hc hB
  refine ⟨2 * κ * (8 * Real.pi * (1 + c) * B) + C, by positivity,
    fun ρ R θ s q α b hρ hR hθ hρθ h => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hθ0 : 0 < θ :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hρθ) (zero_le_one.trans hρ)
  obtain ⟨s', q', α', b', hs, hq, hα, hb, h', heq⟩ := h.exists_contDiff hR0 le_rfl
  have hsl {t : ℝ} (ht : IsParallelNear κ K ρ R θ (α t)) :=
    h'.isShearSlice (t := t) hκ hK hρ hθ hρθ hs hq hα hb fun z hz hz' => by
      rw [(heq t z hz').2.1]
      exact ht z hz hz'
  refine ⟨fun t => 2 * κ * (∫ z, discCutoff R z * shearDensity c (q' t) (α' t) (b' t) z) +
    C * (R ^ 4 * θ) * t, fun t => 2 * κ * (∫ z, discCutoff R z * shearDensityDeriv c (q' t) (α' t)
      (b' t) (fun w => deriv (fun t' => q' t' w) t) (fun w => deriv (fun t' => α' t' w) t)
      (fun w => deriv (fun t' => b' t' w) t) z) + C * (R ^ 4 * θ), fun t => ?_, fun t ht => ?_,
    fun t t' htt' ht ht' hper => ?_⟩
  · exact (((hasDerivAt_integral_shearDensity hR0 hq hα hb).const_mul (2 * κ)).fun_add
      ((hasDerivAt_id' t).const_mul (C * (R ^ 4 * θ)))).congr_deriv (by rw [mul_one])
  · obtain ⟨h1, h2⟩ := hE ρ R θ _ _ _ _ _ _ _ hR hθ (hsl ht)
    have hev {x x' : ℂ → ℂ} (hx : ∀ w, ‖w‖ < 2 * R → x' w = x w) {z : ℂ} (hz : ‖z‖ < 2 * R) :
        x' =ᶠ[𝓝 z] x := (continuous_norm.continuousAt.eventually_lt_const hz).mono hx
    constructor
    · refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_)) h1
      beta_reduce
      by_cases hz : ‖z‖ < 2 * R
      · rw [(hsl ht).electricField_eq z hz, (heq t z hz).2.1, (heq t z hz).2.2,
          (wirtinger_congr (hev (fun w hw => (heq t w hw).1) hz)).1, ← neg_add', norm_neg]
      · rw [discCutoff_eq_zero hR0 (by linarith), zero_mul, zero_mul]
    · refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_)) h2
      beta_reduce
      by_cases hz : ‖z‖ < 2 * R
      · have h3 := del_congr (heq t z hz).1 (hev (fun w hw => (heq t w hw).2.1) hz)
        have h4 := del_congr (heq t z hz).1 (hev (fun w hw => (heq t w hw).2.2) hz)
        rw [(hsl ht).timeDerivative_first z hz, along, along, h3.1, h3.2, h4.1, ← neg_add',
          norm_neg]
      · rw [discCutoff_eq_zero hR0 (by linarith), zero_mul, zero_mul]
  · have h1 := (abs_le.1 ((hsl ht).abs_integral_shearDensity_sub_le (hsl ht') hc hR hB
      fun z hz => ?_)).2
    · have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
      have h3 : 0 ≤ 2 * κ * (8 * Real.pi * (1 + c) * B) * ((t' - t) * (R ^ 4 * θ)) :=
        mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 htt') (by positivity))
      have h4 : 0 ≤ C * (R ^ 4 * θ) := by positivity
      linarith
    · obtain rfl | hper := hper
      · rw [zero_mul, zero_mul]
      · rw [h'.curvature_plane t' z hz, h'.curvature_plane t z hz, (heq t z hz).2.1,
          (heq t z hz).2.2, (heq t' z hz).2.1, (heq t' z hz).2.2, (hper z hz).1, (hper z hz).2]

end SeibergWitten.VortexLine
