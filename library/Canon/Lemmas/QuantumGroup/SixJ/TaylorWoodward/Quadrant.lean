import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.OrthantGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Gaussian integral over a quadrant

For a symmetric `2 × 2` matrix with unit diagonal and off-diagonal entry `c` the mass of the
quadrant is `arccos c / √(1 - c²)`.
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set

namespace QuantumGroup.SixJAsymptotic

theorem integral_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-b * x ^ 2)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) = 1 / (2 * b) := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => -Real.exp (-b * x ^ 2) / (2 * b))
      (x * Real.exp (-b * x ^ 2)) x := fun x _ =>
    ((((hasDerivAt_pow 2 x).const_mul (-b)).exp.neg).div_const (2 * b)).congr_deriv (by
      simp; field_simp)
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-b * x ^ 2) / (2 * b)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => -b * x ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h).neg.div_const (2 * b)
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-b * x ^ 2) := fun x hx =>
    mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  simp
  field_simp

theorem integral_inv_quadratic {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (fun t : ℝ => (1 + 2 * c * t + t ^ 2)⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (1 + 2 * c * t + t ^ 2)⁻¹ = Real.arccos c / √(1 - c ^ 2) := by
  have hs : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  set s := √(1 - c ^ 2)
  have hs0 : 0 < s := Real.sqrt_pos.2 hs
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hs.le
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => Real.arctan ((t + c) / s) / s)
      (1 + 2 * c * t + t ^ 2)⁻¹ t := fun t _ => by
    have hne : 1 + 2 * c * t + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (t + c)]
    refine ((((hasDerivAt_id t).add_const c).div_const s).arctan.div_const s).congr_deriv ?_
    simp only [id]
    rw [show 1 + 2 * c * t + t ^ 2 = s ^ 2 + (t + c) ^ 2 by rw [hs2]; ring]
    field_simp
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + 2 * c * t + t ^ 2)⁻¹ := fun t _ =>
    inv_nonneg.2 (by nlinarith [sq_nonneg (t + c)])
  have hlim : Tendsto (fun t => Real.arctan ((t + c) / s) / s) atTop (𝓝 (Real.pi / 2 / s)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      ((tendsto_atTop_add_const_right _ c tendsto_id).atTop_div_const hs0)).div_const s
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim, zero_add, Real.arccos,
    Real.arcsin_eq_arctan hc]
  ring

/-- **The quadrant.** -/
theorem orthantMass_two {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) (h0 : G 0 0 = 1)
    (h1 : G 1 1 = 1) :
    orthantMass G = Real.arccos (G 0 1) / √(1 - G 0 1 ^ 2) := by
  set c := G 0 1 with hcdef
  have h10 : G 1 0 = c := by simpa using hG.isHermitian.apply 0 1
  have hdet := hG.det_pos
  rw [det_fin_two, h0, h1, h10] at hdet
  have hc : c ∈ Ioo (-1 : ℝ) 1 := by
    have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one c).1 (by nlinarith))
    exact this
  set q := fun t : ℝ => 1 + 2 * c * t + t ^ 2 with hqdef
  have hq : ∀ t, 0 < q t := fun t => by nlinarith [sq_nonneg (t + c)]
  set e := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm _
  have hpre : e ⁻¹' orthant 2 = Ici 0 ×ˢ Ici 0 := by
    ext p
    simp [orthant, e, MeasurableEquiv.finTwoArrow, Fin.forall_fin_two, Prod.le_def]
  have hval : ∀ x y : ℝ, quadGauss G (e (x, y)) =
      Real.exp (-(x ^ 2 + 2 * c * x * y + y ^ 2) / 2) := fun x y => by
    simp [quadGauss, e, MeasurableEquiv.finTwoArrow, dotProduct, mulVec, Fin.sum_univ_two, h0, h1,
      h10, hcdef]
    ring_nf
  have hint : Integrable (fun p => quadGauss G (e p))
      ((volume.restrict (Ici (0 : ℝ))).prod (volume.restrict (Ici (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← hpre, ← Measure.volume_eq_prod]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 (integrableOn_quadGauss hG)
  rw [orthantMass, ← he.setIntegral_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod _ hint]
  simp only [hval, integral_Ici_eq_integral_Ioi]
  have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.exp (-(x ^ 2 + 2 * c * x * y + y ^ 2) / 2) =
      ∫ t in Ioi (0 : ℝ), x * Real.exp (-(q t / 2) * x ^ 2) := fun x hx => by
    have h := integral_comp_mul_left_Ioi
      (fun y => Real.exp (-(x ^ 2 + 2 * c * x * y + y ^ 2) / 2)) 0 (mem_Ioi.1 hx)
    rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (ne_of_gt hx)] at h
    rw [integral_const_mul, ← h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hqdef]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hint2 : Integrable (Function.uncurry fun x t : ℝ => x * Real.exp (-(q t / 2) * x ^ 2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff' ?_).2 ⟨Eventually.of_forall fun t =>
      (integral_mul_exp_neg_mul_sq (half_pos (hq t))).1, ?_⟩
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hqdef, Function.uncurry_def]
      fun_prop
    · refine (integral_inv_quadratic hc).1.congr_fun (fun t _ => ?_) measurableSet_Ioi
      have := (integral_mul_exp_neg_mul_sq (half_pos (hq t))).2
      rw [mul_div_cancel₀ _ two_ne_zero, one_div] at this
      show (q t)⁻¹ = _
      rw [← this]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp [Function.uncurry, abs_of_pos (mem_Ioi.1 hx)]
  rw [integral_integral_swap hint2, ← (integral_inv_quadratic hc).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [(integral_mul_exp_neg_mul_sq (half_pos (hq t))).2, mul_div_cancel₀ _ two_ne_zero, one_div]

end QuantumGroup.SixJAsymptotic
