/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.KleinDevelopment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An ideal triangle has finite area

The standard ideal triangle is covered by the half-strip above height `1/2` and its two images
under the rotations of the triangle, and the half-strip has finite area.  So every ideal triangle
given by vectors of the plane has finite area.

## Main statements

* `Teichmuller.volume_halfStrip_lt_top`: the half-strip.
* `Teichmuller.volume_standardTriangle_lt_top`: the standard triangle.
* `Teichmuller.volume_horoSide_nonpos_lt_top`: a triangle of vectors.
-/

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups ENNReal

namespace Teichmuller

/-- The half-strip above height `1/2` over an interval of length one has finite area. -/
theorem volume_halfStrip_lt_top :
    volume {z : ℍ | z.re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ z.im} < ⊤ := by
  have hg : ∫⁻ y in Set.Ioi (1 / 4 : ℝ), ENNReal.ofReal (y ^ (-2 : ℝ)) < ⊤ :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)).lintegral_lt_top
  set B : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-1) 0 ×ˢ Set.Ioi (1 / 4))
  have hsub : UpperHalfPlane.coe '' {z : ℍ | z.re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ z.im} ⊆ B := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, show (1 / 4 : ℝ) < z.im by linarith⟩
  rw [volume_eq_lintegral]
  calc _ ≤ ∫⁻ w in B, ((1 / ‖w.im‖₊) ^ 2 : NNReal) := lintegral_mono_set hsub
    _ = ∫⁻ w in B, (fun a => ENNReal.ofReal (a.2 ^ (-2 : ℝ)))
          (Complex.measurableEquivRealProd w) := by
      refine setLIntegral_congr_fun (Complex.measurableEquivRealProd.measurable
        (measurableSet_Icc.prod measurableSet_Ioi)) fun w hw => ?_
      have h : (1 / 4 : ℝ) < w.im := hw.2
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      change _ = w.im ^ (-2 : ℝ)
      push_cast
      rw [Real.norm_eq_abs, abs_of_pos (by linarith), Real.rpow_neg (by linarith), one_div_pow,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp
    _ = ∫⁻ a in Set.Icc (-1 : ℝ) 0 ×ˢ Set.Ioi (1 / 4 : ℝ), ENNReal.ofReal (a.2 ^ (-2 : ℝ)) :=
      Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb (s := Set.Icc (-1) 0 ×ˢ Set.Ioi (1 / 4))
        Complex.measurableEquivRealProd.measurableEmbedding (fun a => ENNReal.ofReal (a.2 ^ (-2 : ℝ)))
    _ = volume (Set.Icc (-1 : ℝ) 0) * ∫⁻ y in Set.Ioi (1 / 4 : ℝ),
          ENNReal.ofReal (y ^ (-2 : ℝ)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have := lintegral_prod_mul (μ := volume.restrict (Set.Icc (-1 : ℝ) 0))
        (ν := volume.restrict (Set.Ioi (1 / 4 : ℝ))) (f := fun _ => 1)
        (g := fun y => ENNReal.ofReal (y ^ (-2 : ℝ))) aemeasurable_const (by fun_prop)
      simpa using this
    _ < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg

/-- The first rotation of the standard triangle: `0` goes to `∞`. -/
theorem standardTriangle_low_right {z : ℍ} (hz : z ∈ standardTriangle) (hx : -(1 / 2) ≤ z.re)
    (hy : z.im < 1 / 2) {M : SL(2, ℝ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, -1; 1, 0]) :
    (M • z).re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ (M • z).im := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Complex.normSq_apply, coe_re, coe_im] at h3
  have hn : 0 < z.re * z.re + z.im * z.im := by nlinarith [z.im_pos]
  have hc : ((M • z : ℍ) : ℂ) = (-(z : ℂ) - 1) / (z : ℂ) := by
    rw [sl2_smul_coe, hM]
    simp
    ring
  have hre : (M • z).re = -z.re / (z.re * z.re + z.im * z.im) - 1 := by
    rw [← coe_re, hc, Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have him : (M • z).im = z.im / (z.re * z.re + z.im * z.im) := by
    rw [← coe_im, hc, Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hre]; linarith [div_nonneg (neg_nonneg.2 h2) hn.le]
  · rw [hre]
    have := (div_le_one hn).2 (show -z.re ≤ z.re * z.re + z.im * z.im by linarith)
    linarith
  · rw [him, le_div_iff₀ hn]
    nlinarith [z.im_pos, mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 hx)]

/-- The second rotation of the standard triangle: `-1` goes to `∞`. -/
theorem standardTriangle_low_left {z : ℍ} (hz : z ∈ standardTriangle) (hx : z.re ≤ -(1 / 2))
    (hy : z.im < 1 / 2) {M : SL(2, ℝ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 1]) :
    (M • z).re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ (M • z).im := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Complex.normSq_apply, coe_re, coe_im] at h3
  have hn : 0 < (z.re + 1) * (z.re + 1) + z.im * z.im := by nlinarith [z.im_pos]
  have hc : ((M • z : ℍ) : ℂ) = -1 / ((z : ℂ) + 1) := by
    rw [sl2_smul_coe, hM]
    simp
  have hre : (M • z).re = -((z.re + 1) / ((z.re + 1) * (z.re + 1) + z.im * z.im)) := by
    rw [← coe_re, hc, Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have him : (M • z).im = z.im / ((z.re + 1) * (z.re + 1) + z.im * z.im) := by
    rw [← coe_im, hc, Complex.div_im]
    simp [Complex.normSq_apply]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hre]
    have := (div_le_one hn).2
      (show z.re + 1 ≤ (z.re + 1) * (z.re + 1) + z.im * z.im by nlinarith)
    linarith
  · rw [hre]; linarith [div_nonneg (show (0 : ℝ) ≤ z.re + 1 by linarith) hn.le]
  · rw [him, le_div_iff₀ hn]
    nlinarith [z.im_pos, mul_nonneg (show (0 : ℝ) ≤ z.re + 1 by linarith)
      (show (0 : ℝ) ≤ -(1 / 2) - z.re by linarith)]

/-- The standard ideal triangle has finite area. -/
theorem volume_standardTriangle_lt_top : volume standardTriangle < ⊤ := by
  let M : SL(2, ℝ) := ⟨!![-1, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  let M' : SL(2, ℝ) := ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two_of]⟩
  set A := {z : ℍ | z.re ∈ Set.Icc (-1) 0 ∧ 1 / 2 ≤ z.im}
  have hA : MeasurableSet A :=
    ((isClosed_Icc.preimage continuous_re).inter
      (isClosed_le continuous_const continuous_im)).measurableSet
  have hsub : standardTriangle ⊆ A ∪ ((fun z => M • z) ⁻¹' A ∪ (fun z => M' • z) ⁻¹' A) := by
    intro z hz
    by_cases hy : z.im < 1 / 2
    · rcases le_total (-(1 / 2)) z.re with hx | hx
      · exact Or.inr (Or.inl (standardTriangle_low_right hz hx hy rfl))
      · exact Or.inr (Or.inr (standardTriangle_low_left hz hx hy rfl))
    · exact Or.inl ⟨⟨hz.1, hz.2.1⟩, not_lt.1 hy⟩
  refine (measure_mono hsub).trans_lt ?_
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨volume_halfStrip_lt_top, ?_⟩)
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩) <;>
    rw [SMulInvariantMeasure.measure_preimage_smul (μ := (volume : Measure ℍ)) _ hA] <;>
    exact volume_halfStrip_lt_top

/-- An ideal triangle given by vectors has finite area. -/
theorem volume_horoSide_nonpos_lt_top {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W) :
    volume {z : ℍ | horoSide z U V ≤ 0 ∧ horoSide z V W ≤ 0 ∧ horoSide z W U ≤ 0} < ⊤ := by
  have hP : ∀ _ : Unit, 0 < vecDet3 (![U, V, W] 0) (![U, V, W] 1) (![U, V, W] 2) := fun _ => by
    simpa using h
  obtain ⟨ψ, -, hψ⟩ := exists_kleinFace_inverse (P := fun _ : Unit => ![U, V, W]) hP ()
  have hstd := isStandardFace_triNorm_smul (vecDet3_cyclic _ hP () 0)
    (coe_kleinFace (P := fun _ : Unit => ![U, V, W]) hP () 0)
  have hsub : {z : ℍ | horoSide z U V ≤ 0 ∧ horoSide z V W ≤ 0 ∧ horoSide z W U ≤ 0} ⊆
      (fun z => triNorm _ _ _ (vecDet3_cyclic (fun _ : Unit => ![U, V, W]) hP () 0) • z) ⁻¹'
        standardTriangle := by
    rintro z ⟨h1, h2, h3⟩
    have hz : ∀ k, horoSide z (![U, V, W] k) (![U, V, W] (k + 1)) ≤ 0 := fun k => by
      fin_cases k <;> simpa
    rw [Set.mem_preimage, ← hstd.2.1]
    exact ⟨ψ ⟨z, hz⟩, congrArg _ (hψ ⟨z, hz⟩)⟩
  have hm : MeasurableSet standardTriangle :=
    ((isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter (isClosed_le continuous_const
        ((Complex.continuous_normSq.comp continuous_coe).add continuous_re)))).measurableSet
  refine (measure_mono hsub).trans_lt ?_
  rw [SMulInvariantMeasure.measure_preimage_smul (μ := (volume : Measure ℍ)) _ hm]
  exact volume_standardTriangle_lt_top

end Teichmuller
