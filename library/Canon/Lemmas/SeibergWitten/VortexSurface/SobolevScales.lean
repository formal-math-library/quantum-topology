/-
The Sobolev inequality in dimension four with two scales.
-/
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Sobolev inequality with two scales

A function of two complex variables with compact support is bounded in the norm with exponent four
by the derivatives in both variables. If the function changes slowly in one variable then this is
much better than the inequality of Sobolev, and it follows from it by a change of the scales.

## Main result

* `SeibergWitten.VortexSurface.exists_integral_pow_four_le`: the inequality.
-/

open MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace SeibergWitten.VortexSurface

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The inequality of Sobolev for functions of two complex variables. -/
private theorem exists_integral_pow_four_le_sq : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ × ℂ → W,
    ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ p, ‖f p‖ ^ 4 ≤ C * (∫ p, ‖fderiv ℝ f p‖ ^ 2) ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set S : ℝ≥0 := SNormLESNormFDerivOfEqConst W (volume : Measure (ℂ × ℂ)) ((2 : ℝ≥0) : ℝ)
    with hS
  refine ⟨(S : ℝ) ^ 4, by positivity, fun g hg hg2 => ?_⟩
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_eq (F := W) (volume : Measure (ℂ × ℂ)) hg hg2
    (p := 2) (p' := 4) one_le_two (by simp [Complex.finrank_real_complex])
      (by norm_num [Complex.finrank_real_complex])
  rw [← hS,
    MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
      (hg.continuous.memLp_of_hasCompactSupport hg2),
    MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
      ((hg.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hg2.fderiv (𝕜 := ℝ))),
    ← ENNReal.ofReal_coe_nnreal (p := S), ← ENNReal.ofReal_mul S.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hGNS
  simp only [ENNReal.coe_toReal, NNReal.coe_ofNat, Real.rpow_ofNat] at hGNS
  set X : ℝ := ∫ x, ‖g x‖ ^ 4
  set Y : ℝ := ∫ x, ‖fderiv ℝ g x‖ ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have h := pow_le_pow_left₀ (by positivity) hGNS 4
  have hX4 : (X ^ (4 : ℝ)⁻¹) ^ 4 = X := by
    simpa using Real.rpow_inv_natCast_pow hX0 (n := 4) (by norm_num)
  have hY4 : (Y ^ (2 : ℝ)⁻¹) ^ 4 = Y ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    simpa using congrArg (· ^ 2) (Real.rpow_inv_natCast_pow hY0 (n := 2) (by norm_num))
  rwa [hX4, mul_pow, hY4] at h

/-- The best of all scales. -/
private theorem le_of_forall_scale {I C X Z : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (h : ∀ t, 0 < t → I ≤ C * (t ^ 2 * X + (t ^ 2)⁻¹ * Z) ^ 2) : I ≤ 4 * C * X * Z := by
  have h1 (ε : ℝ) (hε : 0 < ε) : I ≤ 4 * C * (X + ε) * (Z + ε) := by
    have hX' : 0 < X + ε := by linarith
    have hZ' : 0 < Z + ε := by linarith
    set r := √((Z + ε) / (X + ε)) with hr
    have hr0 : 0 < r := by positivity
    have hr2 : r ^ 2 * (X + ε) = Z + ε := by
      rw [hr, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hX'.ne']
    refine (h (√r) (Real.sqrt_pos.2 hr0)).trans ?_
    rw [Real.sq_sqrt hr0.le]
    have h2 : r * X + r⁻¹ * Z ≤ 2 * (r * (X + ε)) := by
      have h3 : r⁻¹ * (Z + ε) = r * (X + ε) := by
        rw [← hr2]
        field_simp
      have h4 : r⁻¹ * Z ≤ r⁻¹ * (Z + ε) := by gcongr; linarith
      nlinarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : (2 * (r * (X + ε))) ^ 2 = 4 * (X + ε) * (Z + ε) := by
      rw [← hr2]
      ring
    rw [h4] at h3
    linarith [mul_le_mul_of_nonneg_left h3 hC]
  have h2 : Filter.Tendsto (fun ε : ℝ => 4 * C * (X + ε) * (Z + ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * C * (X + 0) * (Z + 0))) :=
    ((by fun_prop : Continuous fun ε : ℝ => 4 * C * (X + ε) * (Z + ε)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [add_zero, add_zero] at h2
  exact ge_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin h1)

/-- A change of the scales that keeps the volume. -/
private theorem integral_scale {t : ℝ} (ht : 0 < t) {g : ℂ × ℂ → ℝ} (hg : Continuous g)
    (hg' : HasCompactSupport g) :
    Integrable (fun p : ℂ × ℂ => g (t • p.1, t⁻¹ • p.2)) ∧
      ∫ p : ℂ × ℂ, g (t • p.1, t⁻¹ • p.2) = ∫ b, ∫ z, g (b, z) := by
  have h1 : Integrable fun p : ℂ × ℂ => g (t • p.1, t⁻¹ • p.2) := by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (hg'.comp_homeomorph
      ((Homeomorph.smulOfNeZero t ht.ne').prodCongr (Homeomorph.smulOfNeZero t⁻¹ (by positivity))))
  refine ⟨h1, (integral_prod _ h1).trans ?_⟩
  have h2 (b : ℂ) : ∫ z, g (t • b, t⁻¹ • z) = t ^ 2 * ∫ z, g (t • b, z) := by
    rw [Measure.integral_comp_smul volume fun z => g (t • b, z)]
    simp [Complex.finrank_real_complex]
  simp only [h2]
  rw [integral_const_mul, Measure.integral_comp_smul volume fun b => ∫ z, g (b, z)]
  simp [Complex.finrank_real_complex, ht.ne']

omit [FiniteDimensional ℝ W] in
variable {W} in
/-- The derivative after a change of the scales. -/
private theorem norm_fderiv_scale_sq_le {u : ℂ × ℂ → W} (hu : ContDiff ℝ ∞ u) {t : ℝ} (ht : 0 < t)
    (p : ℂ × ℂ) : ‖fderiv ℝ (fun p : ℂ × ℂ => u (t • p.1, t⁻¹ • p.2)) p‖ ^ 2 ≤
      2 * t ^ 2 * ‖(fderiv ℝ u (t • p.1, t⁻¹ • p.2)).comp (.inl ℝ ℂ ℂ)‖ ^ 2 +
        2 * (t ^ 2)⁻¹ * ‖(fderiv ℝ u (t • p.1, t⁻¹ • p.2)).comp (.inr ℝ ℂ ℂ)‖ ^ 2 := by
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (t • ContinuousLinearMap.id ℝ ℂ).prodMap (t⁻¹ • .id ℝ ℂ)
  set D := fderiv ℝ u (t • p.1, t⁻¹ • p.2)
  have h1 : fderiv ℝ (fun p : ℂ × ℂ => u (t • p.1, t⁻¹ • p.2)) p = D.comp L :=
    (HasFDerivAt.comp (g := u) (f := L) p (hu.differentiable (by simp) _).hasFDerivAt
      L.hasFDerivAt).fderiv
  have h2 : ‖D.comp L‖ ≤ t * ‖D.comp (.inl ℝ ℂ ℂ)‖ + t⁻¹ * ‖D.comp (.inr ℝ ℂ ℂ)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h3 : D.comp L v = t • D.comp (.inl ℝ ℂ ℂ) v.1 + t⁻¹ • D.comp (.inr ℝ ℂ ℂ) v.2 := by
      rw [← map_smul, ← map_smul]
      simp only [ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      ext <;> simp [L]
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by positivity),
      add_mul, mul_assoc, mul_assoc]
    gcongr
    · exact ((D.comp (.inl ℝ ℂ ℂ)).le_opNorm _).trans (by gcongr; exact norm_fst_le v)
    · exact ((D.comp (.inr ℝ ℂ ℂ)).le_opNorm _).trans (by gcongr; exact norm_snd_le v)
  rw [h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  rw [← inv_pow]
  nlinarith [sq_nonneg (t * ‖D.comp (.inl ℝ ℂ ℂ)‖ - t⁻¹ * ‖D.comp (.inr ℝ ℂ ℂ)‖)]

/-- The inequality of Sobolev after a change of the scales. -/
private theorem exists_forall_scale : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ × ℂ → W, ContDiff ℝ ∞ u →
    HasCompactSupport u → ∀ t, 0 < t → ∫ b, ∫ z, ‖u (b, z)‖ ^ 4 ≤
      C * (t ^ 2 * (∫ b, ∫ z, ‖(fderiv ℝ u (b, z)).comp (.inl ℝ ℂ ℂ)‖ ^ 2) +
        (t ^ 2)⁻¹ * ∫ b, ∫ z, ‖(fderiv ℝ u (b, z)).comp (.inr ℝ ℂ ℂ)‖ ^ 2) ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_integral_pow_four_le_sq W
  refine ⟨4 * C, by positivity, fun u hu hus t ht => ?_⟩
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ u) := hus.fderiv (𝕜 := ℝ)
  have hS (M : ℂ →L[ℝ] ℂ × ℂ) : HasCompactSupport fun p => ‖(fderiv ℝ u p).comp M‖ ^ 2 := by
    refine hs.mono fun p hp h0 => hp ?_
    have h0 : fderiv ℝ u p = 0 := h0
    simp [h0]
  have hC' (M : ℂ →L[ℝ] ℂ × ℂ) : Continuous fun p => ‖(fderiv ℝ u p).comp M‖ ^ 2 :=
    (hc.clm_comp continuous_const).norm.pow 2
  have h4' : HasCompactSupport fun p => ‖u p‖ ^ 4 := by
    refine hus.mono fun p hp h0 => hp ?_
    have h0 : u p = 0 := h0
    simp [h0]
  obtain ⟨i1, h2⟩ := integral_scale ht (hC' (.inl ℝ ℂ ℂ)) (hS _)
  obtain ⟨i2, h3⟩ := integral_scale ht (hC' (.inr ℝ ℂ ℂ)) (hS _)
  obtain ⟨-, h4⟩ := integral_scale ht (hu.continuous.norm.pow 4) h4'
  have h5 := h1 (fun p => u (t • p.1, t⁻¹ • p.2)) ((hu.of_le (by simp)).comp (by fun_prop))
    (hus.comp_homeomorph ((Homeomorph.smulOfNeZero t ht.ne').prodCongr
      (Homeomorph.smulOfNeZero t⁻¹ (by positivity))))
  have h6 := integral_mono_of_nonneg (ae_of_all volume fun _ => sq_nonneg _)
    ((i1.const_mul (2 * t ^ 2)).add (i2.const_mul (2 * (t ^ 2)⁻¹)))
    (ae_of_all volume fun p => norm_fderiv_scale_sq_le hu ht p)
  have h7 := (integral_add (i1.const_mul (2 * t ^ 2)) (i2.const_mul (2 * (t ^ 2)⁻¹))).trans
    (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
  rw [h2, h3] at h7
  refine h4.ge.trans (h5.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg fun _ => sq_nonneg _) (h6.trans h7.le) 2) hC).trans (le_of_eq ?_)))
  ring

/-- **The inequality of Sobolev with two scales.** -/
theorem exists_integral_pow_four_le : ∃ C : ℝ, ∀ f : ℂ → ℂ → W,
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) →
    HasCompactSupport (fun p : ℂ × ℂ => f p.1 p.2) →
    ∫ b, ∫ z, ‖f b z‖ ^ 4 ≤ C * (∫ b, ∫ z, ‖fderiv ℝ (fun a => f a z) b‖ ^ 2) *
      ∫ b, ∫ z, ‖fderiv ℝ (f b) z‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_forall_scale W
  refine ⟨4 * C, fun f hf hfc => ?_⟩
  have hd (p : ℂ × ℂ) := (hf.differentiable (by simp) p).hasFDerivAt
  have hb (b z : ℂ) : fderiv ℝ (fun a => f a z) b = _ :=
    (HasFDerivAt.comp (g := fun p : ℂ × ℂ => f p.1 p.2) (f := fun a => (a, z)) b (hd (b, z))
      (hasFDerivAt_prodMk_left b z)).fderiv
  have hz (b z : ℂ) : fderiv ℝ (f b) z = _ :=
    (HasFDerivAt.comp (g := fun p : ℂ × ℂ => f p.1 p.2) (f := fun z => (b, z)) z (hd (b, z))
      (hasFDerivAt_prodMk_right b z)).fderiv
  simp only [hb, hz]
  exact le_of_forall_scale (integral_nonneg fun b => integral_nonneg fun z => sq_nonneg _)
    (integral_nonneg fun b => integral_nonneg fun z => sq_nonneg _) hC (h1 _ hf hfc)

end SeibergWitten.VortexSurface
