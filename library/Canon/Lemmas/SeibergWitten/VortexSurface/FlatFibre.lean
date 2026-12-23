/-
The distance from the modes of a flat vortex in one normal plane.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ModeDistance
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatAdjoint

/-!
# The modes in one normal plane

In a normal plane of a flat vortex of width `ρ⁻¹` the linearised Seiberg-Witten equations bound the
distance of a slow variation from the modes of the first type, and their formal adjoint bounds that
of a slow value from the modes of the second type. The nearest mode is given by integrals over the
plane.

## Main result

* `SeibergWitten.VortexSurface.exists_integral_norm_sub_halfIsometry_le`: the bound.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {g : ℂ → ℝ} {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}

/-- Integrals of functions in lengths `ρ⁻¹`. -/
private theorem integral_scaled {ρ : ℝ} (hρ : 0 < ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℂ → E) : ∫ z : ℂ, F (ρ * z) = (ρ ^ 2)⁻¹ • ∫ z, F z := by
  have h := Measure.integral_comp_smul volume F ρ
  simp only [finrank_real_complex, real_smul] at h
  rw [h, abs_of_pos (by positivity)]

/-- Bessel's inequality for one function. -/
private theorem mul_norm_sq_le_integral {T y : ℂ → EuclideanSpace ℂ (Fin 2)} (hT : MemLp T 2)
    (hy : MemLp y 2) (i3 : Integrable fun z => inner ℂ (T z) (y z)) {a : ℂ}
    (ha : ∫ z, inner ℂ (T z) (y z) = (∫ z, ‖T z‖ ^ 2 : ℝ) * a) :
    (∫ z, ‖T z‖ ^ 2) * ‖a‖ ^ 2 ≤ ∫ z, ‖y z‖ ^ 2 := by
  have i1 := (memLp_two_iff_integrable_sq_norm hT.1).1 hT
  have i2 := (memLp_two_iff_integrable_sq_norm hy.1).1 hy
  have h1 (z : ℂ) : ‖y z - a • T z‖ ^ 2 =
      ‖y z‖ ^ 2 - 2 * (conj a * inner ℂ (T z) (y z)).re + ‖a‖ ^ 2 * ‖T z‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_right, RCLike.re_eq_complex_re,
      ← inner_conj_symm (T z) (y z), ← map_mul, conj_re]
  have h2 : ∫ z, (conj a * inner ℂ (T z) (y z)).re = (∫ z, ‖T z‖ ^ 2) * ‖a‖ ^ 2 := by
    refine (reCLM.integral_comp_comm (i3.const_mul (conj a))).trans ?_
    rw [integral_const_mul, ha, reCLM_apply, mul_left_comm, re_ofReal_mul,
      ← normSq_eq_conj_mul_self, ofReal_re, normSq_eq_norm_sq]
  have h3 : 0 ≤ ∫ z, ‖y z - a • T z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have i4 : Integrable fun z => (conj a * inner ℂ (T z) (y z)).re := (i3.const_mul (conj a)).re
  have h4 : ∫ z, ‖y z - a • T z‖ ^ 2 = (∫ z, ‖y z‖ ^ 2) -
      2 * (∫ z, (conj a * inner ℂ (T z) (y z)).re) + ‖a‖ ^ 2 * ∫ z, ‖T z‖ ^ 2 := by
    simp only [h1]
    refine (integral_add (i2.sub (i4.const_mul 2)) (i1.const_mul _)).trans ?_
    rw [integral_const_mul]
    refine congrArg₂ (· + ·) ((integral_sub i2 (i4.const_mul 2)).trans ?_) rfl
    rw [integral_const_mul]
  rw [h4, h2] at h3
  linarith

/-- **The distance from the modes** in a normal plane. -/
theorem exists_integral_norm_sub_halfIsometry_le (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]} (h : IsFlatFrame v n τ ν w)
      {s : ℝ}, s = 1 ∨ s = -1 → ∀ {ρ : ℝ}, 0 < ρ → ∀ {M : ℂ → ℂ → SpinorPair},
      (∀ c z, M c z = h.halfIsometry s (WithLp.toLp 2 ((ρ * conj c) •
        translationMode κ (realConnection g) (profileSection g) (ρ * z), 0))) →
      ∀ {U : ℂ → SpinorPair}, ContDiff ℝ ∞ U → HasCompactSupport U → ∀ {c : ℂ},
      c = ⟨(∫ z, ⟪M 1 z, U z⟫) / N, (∫ z, ⟪M I z, U z⟫) / N⟩ →
        N * ‖c‖ ^ 2 ≤ ∫ z, ‖U z‖ ^ 2 ∧ Integrable (fun z => ‖U z - M c z‖ ^ 2) ∧
        ρ ^ 2 * ∫ z, ‖U z - M c z‖ ^ 2 ≤
          C * ∫ z, (‖((h.halfIsometry (-s)).symm (flatHessian s v n τ ν (flatForm g ρ v ν)
            (flatSpinor κ g ρ n w) (fun _ => U) 0 z)).snd‖ ^ 2 +
              ρ ^ 2 * ‖((h.halfIsometry s).symm (U z)).snd‖ ^ 2) := by
  obtain ⟨C, hC, hle⟩ := hg.isVortex.exists_integral_norm_sub_smul_le hκ (hg.integral_eq hκ)
  have hN := hg.isVortex.integral_norm_sq_translationMode_pos hκ (hg.integral_eq hκ)
  set T := translationMode κ (realConnection g) (profileSection g)
  set N := ∫ z, ‖T z‖ ^ 2
  have hT : ContDiff ℝ ∞ T := hg.isVortex.contDiff_translationMode
  refine ⟨max C 1, N, by positivity, hN,
    fun {v n τ ν w} h {s} hs {ρ} hρ {M} hM {U} hU hUc {c} hc => ?_⟩
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set J := h.halfIsometry s
  set F : ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) := fun z =>
    J.symm (U ((ρ : ℂ)⁻¹ * z))
  have hF : ContDiff ℝ ∞ F := J.symm.contDiff.comp (hU.comp (contDiff_const.mul contDiff_id))
  have hFc : HasCompactSupport F := by
    have h1 := hUc.comp_homeomorph (Homeomorph.mulLeft₀ (ρ : ℂ)⁻¹ (inv_ne_zero hρ'))
    exact h1.comp_left (g := J.symm) (map_zero _)
  have hL := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).contDiff (n := ∞).comp hF
  set x : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => (F z).fst
  set y : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => (F z).snd
  have hx : ContDiff ℝ ∞ x := hL.fst
  have hy : ContDiff ℝ ∞ y := hL.snd
  have hxc : HasCompactSupport x := hFc.comp_left
    (g := fun p : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) => p.fst) rfl
  have hyc : HasCompactSupport y := hFc.comp_left
    (g := fun p : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) => p.snd) rfl
  have hFz (z : ℂ) : J.symm (U z) = F (ρ * z) := by
    simp only [F]
    rw [inv_mul_cancel_left₀ hρ']
  have hUxy (z : ℂ) : U z = J (WithLp.toLp 2 (x (ρ * z), y (ρ * z))) := by
    have h1 : J (F (ρ * z)) = U z := by rw [← hFz, LinearIsometryEquiv.apply_symm_apply]
    exact h1.symm
  set a : ℂ := (∫ z, inner ℂ (T z) (x z)) / (N : ℝ) with ha
  have hi : Integrable fun z => inner ℂ (T z) (x z) :=
    (hT.continuous.inner hx.continuous).integrable_of_hasCompactSupport
      (hxc.mono fun z hz h0 => hz (by simp_all))
  have hNa : ∫ z, inner ℂ (T z) (x z) = N * a := by
    rw [ha, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  have hk (c : ℂ) : ∫ z, ⟪M c z, U z⟫ = ρ⁻¹ * N * (c * a).re := by
    have h1 (z : ℂ) : ⟪M c z, U z⟫ = ρ * (c * inner ℂ (T (ρ * z)) (x (ρ * z))).re := by
      have h2 (m x y : EuclideanSpace ℂ (Fin 2)) :
          ⟪WithLp.toLp 2 (m, (0 : EuclideanSpace ℂ (Fin 2))), WithLp.toLp 2 (x, y)⟫ =
            (inner ℂ m x).re := by
        rw [WithLp.prod_inner_apply]
        simp [PiLp.inner_apply, Fin.sum_univ_two, Complex.inner]
      rw [hM, hUxy, J.inner_map_map, h2, inner_smul_left, map_mul, conj_ofReal, conj_conj,
        mul_assoc, re_ofReal_mul]
    have h2 : ∫ z, (c * inner ℂ (T z) (x z)).re = N * (c * a).re := by
      refine (reCLM.integral_comp_comm (hi.const_mul c)).trans ?_
      rw [integral_const_mul, hNa, reCLM_apply, mul_left_comm, re_ofReal_mul]
    simp only [h1]
    rw [integral_const_mul, integral_scaled hρ fun z => (c * inner ℂ (T z) (x z)).re, h2,
      smul_eq_mul]
    field_simp
  obtain rfl : c = conj a / ρ := by
    rw [hc, hk, hk]
    refine Complex.ext ?_ ?_
    · rw [div_ofReal_re, conj_re, one_mul]
      field_simp
    · rw [div_ofReal_im, conj_im, I_mul_re]
      field_simp
  have h1 (z : ℂ) : ‖U z - M (conj a / ρ) z‖ ^ 2 =
      ‖x (ρ * z) - a • T (ρ * z)‖ ^ 2 + ‖y (ρ * z)‖ ^ 2 := by
    have h2 : ρ * conj (conj a / ρ) = a := by
      rw [map_div₀, conj_conj, conj_ofReal, mul_div_cancel₀ _ hρ']
    rw [hUxy, hM, h2, ← map_sub, J.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have h2 (z : ℂ) := h.snd_flatHessian_eq hg hs hρ (hx.differentiable (by simp))
    (hy.differentiable (by simp)) hUxy 0 z
  simp only [h1, h2, hFz]
  have hTm : MemLp T 2 := hg.isVortex.memLp_translationMode hκ
  have hx2 : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hxc
  have hxT : MemLp (fun z => x z - a • T z) 2 := hx2.sub (hTm.const_smul a)
  have hL2 : MemLp (linearised κ (realConnection g) (profileSection g) x) 2 :=
    (contDiff_linearised hg.isVortex.contDiff_connection hg.isVortex.contDiff_section
      hx).continuous.memLp_of_hasCompactSupport (.intro hxc fun z hz =>
        (linearised_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hz)).1)
  have hy2 : MemLp y 2 := hy.continuous.memLp_of_hasCompactSupport hyc
  have i1 := (memLp_two_iff_integrable_sq_norm hxT.1).1 hxT
  have i2 := (memLp_two_iff_integrable_sq_norm hy2.1).1 hy2
  refine ⟨?_, ?_, ?_⟩
  · have h0 (z : ℂ) : ‖U z‖ ^ 2 = ‖x (ρ * z)‖ ^ 2 + ‖y (ρ * z)‖ ^ 2 := by
      rw [hUxy, J.norm_map]
      exact WithLp.prod_norm_sq_eq_of_L2 _
    have h3 : N * ‖a‖ ^ 2 ≤ ∫ z, ‖x z‖ ^ 2 := mul_norm_sq_le_integral hTm hx2 hi hNa
    have h4 : 0 ≤ ∫ z, ‖y z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    simp only [h0]
    rw [integral_scaled hρ fun z => ‖x z‖ ^ 2 + ‖y z‖ ^ 2,
      integral_add ((memLp_two_iff_integrable_sq_norm hx2.1).1 hx2) i2, smul_eq_mul, norm_div,
      norm_conj, norm_real, div_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simpa only [Pi.add_apply, real_smul] using (i1.add i2).comp_smul hρ.ne'
  have i3 := (memLp_two_iff_integrable_sq_norm hL2.1).1 hL2
  rw [integral_scaled hρ fun z => ‖x z - a • T z‖ ^ 2 + ‖y z‖ ^ 2, integral_scaled hρ fun z =>
    ‖(ρ : ℂ) • linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 + ρ ^ 2 * ‖y z‖ ^ 2,
    integral_add i1 i2]
  have h3 (z : ℂ) : ‖(ρ : ℂ) • linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 +
      ρ ^ 2 * ‖y z‖ ^ 2 =
        ρ ^ 2 * (‖linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 + ‖y z‖ ^ 2) := by
    rw [norm_smul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [h3]
  rw [integral_const_mul, integral_add i3 i2, smul_eq_mul, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  have h4 := hle x hx hxc
  have h5 : 0 ≤ ∫ z, ‖y z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h6 : 0 ≤ ∫ z, ‖linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_right (le_max_left C 1) h6
  have h8 := mul_le_mul_of_nonneg_right (le_max_right C 1) h5
  have h9 : ∫ z, ‖x z - a • T z‖ ^ 2 ≤
      C * ∫ z, ‖linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 := h4
  linarith

end SeibergWitten.VortexSurface
