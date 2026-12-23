/-
The complex structure of a collar of the Heegaard surface, changed as aligned fields need it.
-/
import Canon.Lemmas.Manifold.Dolbeault.RealChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The squeezed region

Behind the pages of an aligned field the circles of a collar become smaller and smaller. The complex
structure of the collar is changed for this purpose. It is written as the direction `ν` to which it
turns the direction of the curve, and `ν` can be prescribed at the ends as well as in the mean.

## Main definitions

* `SeibergWitten.HeegaardPlug.squeezeTurn`: the direction `ν` for a given derivative.

## Main results

* `SeibergWitten.HeegaardPlug.exists_squeeze`: a function with prescribed ends and integral.
* `SeibergWitten.HeegaardPlug.IsCollar.exists_isSqueeze`: the changed structure.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A periodic function with positive imaginary part on the strip is continued by one that in the
end is `exp (-2 t) I` up to a given small factor, and has a prescribed integral. -/
theorem exists_squeeze {w δ : ℝ} {f : ℂ → ℂ} (hw : 0 < w) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ ∞ f {z | |z.im| < δ}) (hper : ∀ z, f (z + w) = f z)
    (him : ∀ z, |z.im| < δ → 0 < (f z).im) :
    ∃ k₀ > 0, ∀ k ∈ Ioc (0 : ℝ) k₀, ∃ ν : ℂ × ℝ → ℂ,
      ContDiffOn ℝ ∞ ν ({z | |z.im| < δ} ×ˢ univ) ∧
      (∀ z t, ν (z + w, t) = ν (z, t)) ∧ (∀ z t, |z.im| < δ → 0 < (ν (z, t)).im) ∧
      (∀ z, ∀ t ≤ 1 / 8, ν (z, t) = f z) ∧
      (∀ z t, 1 ≤ t → ν (z, t) = k * Real.exp (-2 * t) * I) ∧
      ∀ x : ℝ, ∫ t in Ioi (0 : ℝ), ν (x, t) = f x := by
  -- the least height on the axis
  have hx : ∀ x : ℝ, |(x : ℂ).im| < δ := fun x => by simpa using hδ
  have hg : ContDiff ℝ ∞ fun x : ℝ => f x :=
    contDiffOn_univ.1 (hf.comp ofRealCLM.contDiff.contDiffOn fun x _ => hx x)
  obtain ⟨k₀, hk₀, hkf₀⟩ : ∃ k : ℝ, 0 < k ∧ ∀ x : ℝ, k ≤ (f x).im := by
    obtain ⟨x₀, -, h₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hw.le)
      (continuous_im.comp hg.continuous).continuousOn
    refine ⟨(f x₀).im, him _ (hx x₀), fun x => ?_⟩
    have hp : Function.Periodic (fun x : ℝ => (f x).im) w := fun x => by
      simp only [ofReal_add, hper]
    obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hw x
    rw [hxy]
    exact h₀ (Ico_subset_Icc_self hy)
  refine ⟨k₀, hk₀, fun k ⟨hk, hkk⟩ => ?_⟩
  have hkf (x : ℝ) : k ≤ (f x).im := hkk.trans (hkf₀ x)
  -- the cut-offs
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 8 * t) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ0 : ∀ t, 1 / 4 ≤ t → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ t ≤ 1 / 8, χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hχn : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  have hχl : ∀ t, χ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  let B : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set β : ℝ → ℝ := B.normed volume with hβ
  have hβ0 : ∀ t, t ≤ 1 / 2 ∨ 1 ≤ t → β t = 0 := fun t ht => by
    rw [← Function.notMem_support, hβ, B.support_normed_eq, Metric.mem_ball, Real.dist_eq]
    show ¬ |t - 3 / 4| < 1 / 4
    rw [abs_lt]
    rintro ⟨h1, h2⟩
    rcases ht with h | h <;> linarith
  have hβi : ∫ t in Ioi (0 : ℝ), β t = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hβ0 t (Or.inl (by
      rw [mem_Ioi, not_lt] at ht
      linarith))]
    exact B.integral_normed
  -- the integrals
  set E : ℝ → ℝ := fun t => Real.exp (-2 * t) with hE
  have hE0 : ∀ t, 0 < E t := fun t => Real.exp_pos _
  have hEs : ContDiff ℝ ∞ E := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hEi : IntegrableOn E (Ioi 0) := exp_neg_integrableOn_Ioi 0 two_pos
  have hE1 : ∫ t in Ioi (0 : ℝ), 2 * E t = 1 := by
    rw [integral_const_mul, hE, integral_exp_mul_Ioi (by norm_num)]
    norm_num
  have hle : ∀ t, χ t + (1 - χ t) * E t ≤ 2 * E t := fun t => by
    rcases le_total (1 / 4) t with h | h
    · rw [hχ0 t h]
      linarith [hE0 t]
    · have h1 : 1 - 2 * t ≤ E t := by
        have := Real.add_one_le_exp (-2 * t)
        linarith
      have h2 : χ t * (1 - E t) ≤ 1 / 2 := by
        rcases le_total (E t) 1 with h3 | h3
        · exact (mul_le_of_le_one_left (by linarith) (hχl t)).trans (by linarith)
        · exact (mul_nonpos_of_nonneg_of_nonpos (hχn t) (by linarith)).trans (by norm_num)
      linarith
  have hχi : IntegrableOn χ (Ioi 0) := Integrable.mono' (hEi.const_mul 2)
    hχs.continuous.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hχn t)]
      linarith [hle t, mul_nonneg (sub_nonneg.2 (hχl t)) (hE0 t).le])
  have hχE : IntegrableOn (fun t => (1 - χ t) * E t) (Ioi 0) := Integrable.mono' (hEi.const_mul 2)
    ((continuous_const.sub hχs.continuous).mul hEs.continuous).aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (hχl t)) (hE0 t).le)]
      linarith [hle t, hχn t])
  set c : ℝ := ∫ t in Ioi (0 : ℝ), χ t with hc
  set e : ℝ := ∫ t in Ioi (0 : ℝ), (1 - χ t) * E t with he
  have he0 : 0 ≤ e := integral_nonneg fun t => mul_nonneg (sub_nonneg.2 (hχl t)) (hE0 t).le
  have hce : c + e ≤ 1 := by
    rw [hc, he, ← integral_add hχi hχE]
    exact (integral_mono (hχi.add hχE) (hEi.const_mul 2) hle).trans_eq hE1
  -- the continuation
  set m : ℝ → ℂ := fun x => (1 - c) • f x - e • (k * I) with hm
  have hms : ContDiff ℝ ∞ m := (hg.const_smul (1 - c)).sub contDiff_const
  have hm0 : ∀ x, 0 ≤ (m x).im := fun x => by
    have h1 : (m x).im = (1 - c) * (f x).im - e * k := by
      simp [hm]
    rw [h1]
    nlinarith [hkf x, mul_le_mul_of_nonneg_left (hkf x) (show 0 ≤ 1 - c by linarith)]
  refine ⟨fun p => χ p.2 • f p.1 + ((1 - χ p.2) * E p.2) • (k * I) + β p.2 • m p.1.re, ?_,
    fun z t => ?_, fun z t hz => ?_, fun z t ht => ?_, fun z t ht => ?_, fun x => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.2 := contDiff_snd
    have hβs : ContDiff ℝ ∞ β := B.contDiff_normed
    exact (((hχs.comp h2).contDiffOn.smul (hf.comp contDiff_fst.contDiffOn fun p hp => hp.1)).add
      (((contDiff_const.sub (hχs.comp h2)).mul (hEs.comp h2)).smul contDiff_const).contDiffOn).add
      ((hβs.comp h2).smul (hms.comp (reCLM.contDiff.comp contDiff_fst))).contDiffOn
  · simp only [hm, hper, add_re, ofReal_re, ofReal_add]
  · have h1 : 0 < χ t * (f z).im + (1 - χ t) * (E t * k) := by
      rcases (hχn t).eq_or_lt with h | h
      · rw [← h]
        simpa using mul_pos (hE0 t) hk
      · exact add_pos_of_pos_of_nonneg (mul_pos h (him z hz))
          (mul_nonneg (sub_nonneg.2 (hχl t)) (mul_pos (hE0 t) hk).le)
    have h2 : 0 ≤ β t * (m z.re).im := mul_nonneg (B.nonneg_normed t) (hm0 _)
    simp only [add_im, smul_im, im_ofReal_mul, I_im, mul_one, smul_eq_mul]
    linarith
  · simp only [hχ1 t ht, hβ0 t (Or.inl (by linarith)), one_smul, sub_self, zero_mul, zero_smul,
      add_zero]
  · simp only [hχ0 t (by linarith), hβ0 t (Or.inr ht), zero_smul, sub_zero, one_mul, add_zero,
      zero_add, hE, real_smul]
    ring
  · have h1 := hχi.smul_const (f x)
    have h2 := hχE.smul_const (k * I)
    have h3 := (B.integrable_normed (μ := volume)).integrableOn (s := Ioi 0) |>.smul_const (m x)
    have h4 := integral_add (h1.add h2) h3
    simp only [Pi.add_apply] at h4
    simp only [ofReal_re]
    rw [h4, integral_add h1 h2, integral_smul_const, integral_smul_const, integral_smul_const, hβi,
      hm]
    module

/-- The complex number that a real-linear map with the values `a` at `1` and `b` at `i` takes to
`i a`. -/
def squeezeTurn (a b : ℂ) : ℂ := ⟨-(conj a * b).re / (conj a * b).im, normSq a / (conj a * b).im⟩

theorem conj_mul_mul_mul (c a b : ℂ) : conj (c * a) * (c * b) = (normSq c : ℂ) * (conj a * b) := by
  rw [normSq_eq_conj_mul_self, map_mul]
  ring

theorem squeezeTurn_mul {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    squeezeTurn (c * a) (c * b) = squeezeTurn a b := by
  have hc' : normSq c ≠ 0 := by simpa using hc
  rw [squeezeTurn, squeezeTurn, conj_mul_mul_mul, re_ofReal_mul, im_ofReal_mul, map_mul, ← mul_neg,
    mul_div_mul_left _ _ hc', mul_div_mul_left _ _ hc']

theorem contDiffAt_squeezeTurn {a b : ℂ → ℂ} {z : ℂ} (ha : ContDiffAt ℝ ∞ a z)
    (hb : ContDiffAt ℝ ∞ b z) (h : (conj (a z) * b z).im ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => squeezeTurn (a z) (b z)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z => conj (a z) * b z) z :=
    (conjCLE.contDiff.contDiffAt.comp z ha).mul hb
  have h2 : ContDiffAt ℝ ∞ (fun z => normSq (a z)) z := by
    have h3 : ContDiffAt ℝ ∞ (fun z => (conj (a z) * a z).re) z := reCLM.contDiff.contDiffAt.comp z
      ((conjCLE.contDiff.contDiffAt.comp z ha).mul ha)
    simpa only [← normSq_eq_conj_mul_self, ofReal_re] using h3
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    (((reCLM.contDiff.contDiffAt.comp z h1).neg.div (imCLM.contDiff.contDiffAt.comp z h1) h).prodMk
      (h2.div (imCLM.contDiff.contDiffAt.comp z h1) h))

theorem re_mul_add_im_mul_squeezeTurn {a b : ℂ} (h : (conj a * b).im ≠ 0) :
    (squeezeTurn a b).re * a + (squeezeTurn a b).im * b = I * a := by
  have h1 : (conj a * b).im = a.re * b.im - a.im * b.re := by
    simp only [mul_im, conj_re, conj_im]
    ring
  have h2 : (conj a * b).re = a.re * b.re + a.im * b.im := by
    simp only [mul_re, conj_re, conj_im]
    ring
  rw [squeezeTurn, h2, normSq_apply]
  generalize (conj a * b).im = J at h h1
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    field_simp
    rw [h1]
    ring
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    field_simp
    rw [h1]
    ring

/-- The derivative of a map in a fixed chart of a Riemann surface. -/
theorem exists_fderiv_chartAt_comp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {P : ℂ → S} {z : ℂ} {y : S} (hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)
    (hy : P z ∈ (chartAt ℂ y).source) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v : ℂ, fderiv ℝ (chartAt ℂ y ∘ P) z v =
      c * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z v) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  have hz : P z ∈ (extChartAt 𝓘(ℂ) (P z)).source := mem_extChartAt_source (P z)
  have hy' : P z ∈ (extChartAt 𝓘(ℂ) y).source := by rwa [extChartAt_source]
  have h1 := mfderiv_comp z (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ y) hy) hP
  rw [mfderiv_chartAt_eq_tangentCoordChange hy, Manifold.tangentCoordChange_real hz hy',
    mfderiv_eq_fderiv] at h1
  have hL : ∀ (L : ℂ →L[ℂ] ℂ) (u : ℂ), L u = L 1 * u := fun L u => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨tangentCoordChange 𝓘(ℂ) (P z) y (P z) 1, fun h0 => ?_, fun v => ?_⟩
  · have h2 := tangentCoordChange_comp (I := 𝓘(ℂ)) (v := (1 : ℂ)) ⟨⟨hz, hy'⟩, hz⟩
    rw [h0, map_zero, tangentCoordChange_self hz] at h2
    exact zero_ne_one h2
  · have h3 : (show ℂ from fderiv ℝ (chartAt ℂ y ∘ P) z v) =
        tangentCoordChange 𝓘(ℂ) (P z) y (P z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z v) :=
      congrArg (fun L => L v) h1
    exact h3.trans (hL _ _)

/-- **The squeezed region**: the complex structure of a collar can be changed as prescribed, with a
given small factor in the end. -/
theorem IsCollar.exists_isSqueeze {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {C : Set S} {w δ : ℝ} {P : ℂ → S} (h : IsCollar C w δ P) (hw : 0 < w)
    (hδ : 0 < δ)
    (hor : ∀ z : ℂ, |z.im| < δ → 0 < (conj (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (1 : ℂ)) *
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z I)).im) :
    ∃ k₀ > 0, ∀ k ∈ Ioc (0 : ℝ) k₀, ∃ ν, IsSqueeze w δ P ν ∧
      ∀ z t, |z.im| < δ → 1 ≤ t → ν (z, t) = k * Real.exp (-2 * t) * I := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hU : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (continuous_abs.comp continuous_im)
    continuous_const
  set D : ℂ → ℂ → ℂ := fun z v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z v with hD
  have hPs : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z := fun z hz =>
    h.contMDiffOn.contMDiffAt (hU.mem_nhds hz)
  have him : ∀ z : ℂ, |(z + w).im| < δ ↔ |z.im| < δ := fun z => by simp
  have hDw : ∀ z : ℂ, |z.im| < δ → ∀ v, D (z + w) v = D z v := fun z hz v => by
    have h1 : P ∘ (fun z : ℂ => z + w) =ᶠ[𝓝 z] P := by
      filter_upwards [hU.mem_nhds hz] with z' hz'
      exact ((h.eq_iff z' (z' + w) hz' ((him z').2 hz')).2 ⟨1, by simp⟩).symm
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + w) z (ContinuousLinearMap.id ℝ ℂ) :=
      ((hasFDerivAt_id z).add_const (w : ℂ)).hasMFDerivAt
    rw [mfderiv_comp z ((hPs _ ((him z).2 hz)).mdifferentiableAt (by simp)) h3.mdifferentiableAt,
      h3.mfderiv] at h2
    exact congrArg (fun L => L v) h2
  set f : ℂ → ℂ := fun z => if |z.im| < δ then squeezeTurn (D z 1) (D z I) else 0 with hf
  have hf1 : ∀ z : ℂ, |z.im| < δ → f z = squeezeTurn (D z 1) (D z I) := fun z hz => if_pos hz
  have hfs : ContDiffOn ℝ ∞ f {z | |z.im| < δ} := fun z₀ hz₀ => by
    set g : ℂ → ℂ := chartAt ℂ (P z₀) ∘ P with hg
    have hgs : ContDiffAt ℝ ∞ g z₀ := (contMDiffAt_iff_target.1 (hPs z₀ hz₀)).2.contDiffAt
    have hgD : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) z₀ := fun v =>
      (hgs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hev : ∀ᶠ z in 𝓝 z₀, |z.im| < δ ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ v, fderiv ℝ g z v = c * D z v := by
      filter_upwards [hU.mem_nhds hz₀, (hPs z₀ hz₀).continuousAt.preimage_mem_nhds
        (chart_source_mem_nhds ℂ (P z₀))] with z hz hz'
      exact ⟨hz, exists_fderiv_chartAt_comp ((hPs z hz).mdifferentiableAt (by simp)) hz'⟩
    refine ((contDiffAt_squeezeTurn (hgD 1) (hgD I) ?_).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    · obtain ⟨-, c, hc, hcD⟩ := hev.self_of_nhds
      rw [hcD, hcD, conj_mul_mul_mul, im_ofReal_mul]
      exact mul_ne_zero (by simpa using hc) (hor z₀ hz₀).ne'
    · filter_upwards [hev] with z hz
      obtain ⟨hz, c, hc, hcD⟩ := hz
      rw [hf1 z hz, hcD, hcD, squeezeTurn_mul hc]
  obtain ⟨k₀, hk₀, hν⟩ := exists_squeeze hw hδ hfs (fun z => by
    by_cases hz : |z.im| < δ
    · rw [hf1 z hz, hf1 _ ((him z).2 hz), hDw z hz, hDw z hz]
    · rw [hf]
      simp only [him, if_neg hz]) fun z hz => by
    rw [hf1 z hz]
    refine div_pos (normSq_pos.2 fun h0 => ?_) (hor z hz)
    have h1 := hor z hz
    change 0 < (conj (D z 1) * D z I).im at h1
    simp [h0] at h1
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  obtain ⟨ν, h1, h2, h3, h4, h5, h6⟩ := hν k hk
  refine ⟨ν, ⟨h1, h2, h3, fun z t hz ht => ?_, ⟨k, hk.1, fun z t _ => h5 z t⟩, fun x => ?_⟩,
    fun z t _ => h5 z t⟩
  · rw [h4 z t ht, hf1 z hz]
    have hL : ∀ (L : ℂ →L[ℝ] ℂ) (v : ℂ), L v = v.re * L 1 + v.im * L I := fun L v => by
      rw [← real_smul, ← real_smul, ← map_smul, ← map_smul, ← map_add, real_smul, real_smul,
        mul_one, re_add_im]
    exact (hL _ _).trans (re_mul_add_im_mul_squeezeTurn (hor z hz).ne')
  · rw [h6, h4 _ _ (by norm_num)]

end SeibergWitten.HeegaardPlug
