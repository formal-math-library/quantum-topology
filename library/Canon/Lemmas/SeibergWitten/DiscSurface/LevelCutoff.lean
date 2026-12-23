/-
Cut-offs along the levels of an integral.
-/
import Canon.Lemmas.Calculus.SmoothTransition
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cut-offs along levels

In a wall the natural distance is measured by its coefficient `m`. A function is cut off along the
levels of the integral of `m` along the horizontal lines.

## Main results

* `SeibergWitten.DiscSurface.contDiffOn_lineIntegral`: the integral along the horizontal lines.
* `SeibergWitten.DiscSurface.exists_levelCutoff`: the cut-offs.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The integral of a function along the horizontal lines. -/
theorem contDiffOn_lineIntegral {x₁ : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hUx : ∀ z ∈ U, ∀ x ∈ uIcc x₁ z.re, (x + z.im * I : ℂ) ∈ U) {m : ℂ → ℝ}
    (hm : ContDiffOn ℝ ∞ m U) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ∫ x in x₁..z.re, m (x + z.im * I)) U ∧
      ∀ z ∈ U, fderiv ℝ (fun z : ℂ => ∫ x in x₁..z.re, m (x + z.im * I)) z 1 = m z ∧
        fderiv ℝ (fun z : ℂ => ∫ x in x₁..z.re, m (x + z.im * I)) z I =
          ∫ x in x₁..z.re, fderiv ℝ m (x + z.im * I) I := by
  let γ (y : ℂ × ℝ) : ℂ := (x₁ + y.2 * (y.1.re - x₁) : ℝ) + y.1.im * I
  let f (y : ℂ × ℝ) : ℝ := (y.1.re - x₁) * m (γ y)
  have h1 (F : ℂ → ℝ) (z : ℂ) : ∫ x in x₁..z.re, F (x + z.im * I) =
      ∫ t in (0 : ℝ)..1, (z.re - x₁) * F (γ (z, t)) := by
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun x : ℝ => F (x + z.im * I)) (z.re - x₁) x₁
    simp only [mul_zero, mul_one, add_zero, add_sub_cancel, smul_eq_mul] at this
    rw [← this]
    simp only [γ, mul_comm]
  have hγ : ContDiff ℝ ∞ γ := (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_snd.mul
    ((reCLM.contDiff.comp contDiff_fst).sub contDiff_const)))).add
      ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_fst)).mul contDiff_const)
  have hm' (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ ∞ m (γ (z, t)) := by
    refine hm.contDiffAt (hU.mem_nhds (hUx z hz _ ?_))
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hf (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ ∞ f (z, t) :=
    ((reCLM.contDiff.comp contDiff_fst).sub contDiff_const).contDiffAt.mul
      ((hm' z hz t ht).comp (z, t) hγ.contDiffAt)
  have h2 (z : ℂ) (hz : z ∈ U) :
      ContDiffAt ℝ ∞ (fun z : ℂ => ∫ x in x₁..z.re, m (x + z.im * I)) z := by
    simp only [h1 m]
    exact FurtherTheory.Faithful.contDiffAt_integral (hf z hz)
  refine ⟨fun z hz => (h2 z hz).contDiffWithinAt, fun z hz => ⟨?_, ?_⟩⟩
  · have h3 : HasDerivAt (fun x : ℝ => (x + z.im * I : ℂ)) 1 z.re :=
      ofRealCLM.hasDerivAt.add_const _
    have h4 := ((h2 z hz).differentiableAt (by simp)).hasFDerivAt
    rw [← re_add_im z] at h4
    have h5 := h4.comp_hasDerivAt z.re h3
    have h6 : Continuous fun x : ℝ => (x + z.im * I : ℂ) := by fun_prop
    have h7 : ContinuousOn (fun x : ℝ => m (x + z.im * I)) {x | (x + z.im * I : ℂ) ∈ U} :=
      hm.continuousOn.comp h6.continuousOn fun x hx => hx
    have h8 : z.re ∈ {x : ℝ | (x + z.im * I : ℂ) ∈ U} := hUx z hz _ right_mem_uIcc
    have h9 := h5.unique (f₁' := m (z.re + z.im * I)) (by
      simpa [Function.comp_def] using intervalIntegral.integral_hasDerivAt_right
        (h7.mono (hUx z hz)).intervalIntegrable
        (h7.stronglyMeasurableAtFilter (hU.preimage h6) _ h8)
        (h7.continuousAt ((hU.preimage h6).mem_nhds h8)))
    rwa [re_add_im] at h9
  · have h3 (t : ℝ) (ht : t ∈ Icc 0 1) :
        fderiv ℝ f (z, t) (I, 0) = (z.re - x₁) * fderiv ℝ m (γ (z, t)) I := by
      refine ((((hf z hz t ht).differentiableAt (by simp)).hasFDerivAt).hasLineDerivAt
        (I, 0)).unique
        (((((hm' z hz t ht).differentiableAt (by simp)).hasFDerivAt).hasLineDerivAt I).const_mul
          (z.re - x₁) |>.congr_of_eventuallyEq (.of_forall fun y => ?_))
      simp [f, γ, add_mul, add_assoc]
    simp only [h1 m, h1 fun z => fderiv ℝ m z I]
    rw [FurtherTheory.Faithful.fderiv_integral fun t ht => (hf z hz t ht).of_le (by simp)]
    exact intervalIntegral.integral_congr fun t ht => h3 t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)

/-- A step of length `h`. -/
theorem exists_step : ∃ C > 0, ∀ (b : ℝ) {h : ℝ}, 0 < h → ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ s, θ s ∈ Icc 0 1) ∧ (∀ s ≤ b, θ s = 1) ∧ (∀ s, b + h ≤ s → θ s = 0) ∧
      ∀ s, deriv θ s ≤ 0 ∧ |deriv θ s| ≤ C / h ∧ (deriv θ s ≠ 0 → s ∈ Icc b (b + h)) := by
  obtain ⟨c, hc⟩ := Real.smoothTransition.exists_norm_iteratedFDeriv_le 1
  refine ⟨max c 1, by positivity, fun b h hh => ?_⟩
  let θ (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - b) / h)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h))
  have h1 (s : ℝ) (hs : s ≤ b) : θ s = 1 := by
    simp only [θ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hs) hh.le), sub_zero]
  have h0 (s : ℝ) (hs : b + h ≤ s) : θ s = 0 := by
    simp only [θ, Real.smoothTransition.one_of_one_le (x := (s - b) / h)
      ((one_le_div hh).2 (by linarith)), sub_self]
  have hθa : Antitone θ := fun x y hxy =>
    sub_le_sub_left (Real.smoothTransition.monotone (by gcongr)) 1
  refine ⟨θ, hθ, fun s => ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩, h1, h0, fun s => ⟨?_, ?_, fun hs => ?_⟩⟩
  · exact hθa.deriv_nonpos
  · have h2 : HasDerivAt θ (-(deriv Real.smoothTransition ((s - b) / h) * (1 / h))) s :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp s
        (((hasDerivAt_id s).sub_const b).div_const h)).const_sub 1
    have h3 := hc ((s - b) / h)
    rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at h3
    rw [h2.deriv, abs_neg, mul_one_div, abs_div, abs_of_pos hh]
    gcongr
    exact h3.trans (le_max_left _ _)
  · by_contra hs'
    rw [mem_Icc, not_and_or, not_le, not_le] at hs'
    rcases hs' with hs' | hs'
    · exact hs ((EventuallyEq.deriv_eq (f := fun _ => 1) ((eventually_lt_nhds hs').mono fun y hy =>
        h1 y hy.le)).trans (deriv_const s 1))
    · exact hs ((EventuallyEq.deriv_eq (f := fun _ => 0) ((eventually_gt_nhds hs').mono fun y hy =>
        h0 y hy.le)).trans (deriv_const s 0))

/-- **Cut-offs along the levels** of the integral of `m` along the horizontal lines. -/
theorem exists_levelCutoff : ∃ C > 0, ∀ {κ b h x₀ x₁ : ℝ} {U : Set ℂ} {m : ℂ → ℝ}, IsOpen U →
    (∀ z ∈ U, ∀ x : ℝ, (x + z.im * I : ℂ) ∈ U) → ContDiffOn ℝ ∞ m U → 0 ≤ κ → 0 ≤ b → 0 < h →
    x₁ ≤ x₀ → (∀ z ∈ U, z.re < x₀ → 0 < m z ∧ |fderiv ℝ m z I| ≤ κ * m z ∧ κ * (b + h) ≤ m z) →
    (∀ z ∈ U, b + h < ∫ x in x₁..x₀, m (x + z.im * I)) → ∃ ψ : ℂ → ℝ, ContDiffOn ℝ 1 ψ U ∧
      ∀ z ∈ U, ψ z ∈ Icc 0 1 ∧ fderiv ℝ ψ z 1 ≤ 0 ∧ |fderiv ℝ ψ z I| ≤ |fderiv ℝ ψ z 1| ∧
        (x₀ ≤ z.re → ψ z = 0) ∧
        (z.re < x₀ → (x₁ ≤ z.re → ∫ x in x₁..z.re, m (x + z.im * I) ≤ b) → ψ z = 1) ∧
        (fderiv ℝ ψ z 1 ≠ 0 → z.re ∈ Ico x₁ x₀ ∧ |fderiv ℝ ψ z 1| ≤ C / h * m z ∧
          ∫ x in x₁..z.re, m (x + z.im * I) ∈ Icc b (b + h)) := by
  obtain ⟨C, hC, hθ⟩ := exists_step
  refine ⟨C, hC, ?_⟩
  intro κ b h x₀ x₁ U m hU hUx hm hκ hb hh hx hm₀ hmh
  obtain ⟨θ, hθ0, hθ2, hθb, hθh, hθ'⟩ := hθ b hh
  have hθ1 : ContDiff ℝ 1 θ := hθ0.of_le (by simp)
  obtain ⟨hσ, hσ'⟩ := contDiffOn_lineIntegral (x₁ := x₁) hU (fun z hz x _ => hUx z hz x) hm
  set σ : ℂ → ℝ := fun z => ∫ x in x₁..z.re, m (x + z.im * I)
  classical
  let ψ (z : ℂ) : ℝ := if z.re < x₀ then θ (σ z) else 0
  have hψ₁ {z : ℂ} (hz : z.re < x₀) : ψ =ᶠ[𝓝 z] θ ∘ σ := by
    filter_upwards [continuous_re.continuousAt.eventually_lt_const hz] with y hy
    exact if_pos hy
  have hψ₀ {z : ℂ} (hz : z ∈ U) (hz' : x₀ ≤ z.re) : ψ =ᶠ[𝓝 z] 0 := by
    rcases hz'.eq_or_lt with hz' | hz'
    · have h1 : b + h < σ z := by
        simpa only [σ, ← hz'] using hmh z hz
      filter_upwards [(hσ.contDiffAt (hU.mem_nhds hz)).continuousAt.eventually_const_lt h1]
        with y hy
      simp only [ψ, hθh _ hy.le, ite_self, Pi.zero_apply]
    · filter_upwards [continuous_re.continuousAt.eventually_const_lt hz'] with y hy
      exact if_neg hy.not_gt
  have hψ' {z : ℂ} (hz : z ∈ U) (hz' : z.re < x₀) (v : ℂ) :
      fderiv ℝ ψ z v = deriv θ (σ z) * fderiv ℝ σ z v := by
    rw [(hψ₁ hz').fderiv_eq, ((hθ1.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt z
      ((hσ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  refine ⟨ψ, fun z hz => ?_, fun z hz => ?_⟩
  · rcases lt_or_ge z.re x₀ with hx' | hx'
    · exact ((hθ1.contDiffAt.comp z ((hσ.contDiffAt (hU.mem_nhds hz)).of_le
        (by simp))).congr_of_eventuallyEq (hψ₁ hx')).contDiffWithinAt
    · exact ((contDiffAt_const (c := 0)).congr_of_eventuallyEq (hψ₀ hz hx')).contDiffWithinAt
  rcases lt_or_ge z.re x₀ with hx' | hx'
  swap
  · have h1 : ψ z = 0 := (hψ₀ hz hx').eq_of_nhds
    have h2 : fderiv ℝ ψ z = 0 := by
      rw [(hψ₀ hz hx').fderiv_eq]
      simp
    simp [h1, h2, hx'.not_gt]
  obtain ⟨hm0, -, hmκ⟩ := hm₀ z hz hx'
  have h1 : ψ z = θ (σ z) := if_pos hx'
  obtain ⟨h2, h3, h4⟩ := hθ' (σ z)
  have h0 (h : z.re < x₁) : σ z < 0 := by
    have h7 : 0 < ∫ x in z.re..x₁, m (x + z.im * I) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx'' => ?_) h
      · exact (hm.continuousOn.comp_continuous (by fun_prop) (hUx z hz)).intervalIntegrable _ _
      · exact (hm₀ _ (hUx z hz x) (by simpa using hx''.2.trans_le hx)).1
    have h8 : σ z = -∫ x in z.re..x₁, m (x + z.im * I) := intervalIntegral.integral_symm _ _
    linarith
  have h5 (h : deriv θ (σ z) ≠ 0) : x₁ ≤ z.re :=
    not_lt.1 fun h6 => (hb.trans (h4 h).1).not_gt (h0 h6)
  have h6 : deriv θ (σ z) ≠ 0 → |fderiv ℝ σ z I| ≤ m z := fun h => by
    rw [(hσ' z hz).2]
    have h7 : |∫ x in x₁..z.re, fderiv ℝ m (x + z.im * I) I| ≤
        ∫ x in x₁..z.re, κ * m (x + z.im * I) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le (h5 h) (.of_forall fun x hx'' => ?_) ?_
      · exact (hm₀ _ (hUx z hz x) (by simpa using hx''.2.trans_lt hx')).2.1
      · exact ((hm.continuousOn.comp_continuous (by fun_prop) (hUx z hz)).const_mul
          κ).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at h7
    exact h7.trans ((mul_le_mul_of_nonneg_left (h4 h).2 hκ).trans hmκ)
  rw [hψ' hz hx', hψ' hz hx', (hσ' z hz).1, h1]
  refine ⟨hθ2 _, mul_nonpos_of_nonpos_of_nonneg h2 hm0.le, ?_, fun h => absurd hx' h.not_gt,
    fun _ h => hθb _ ((lt_or_ge z.re x₁).elim (fun h' => (h0 h').le.trans hb) h), fun h => ?_⟩
  · by_cases h7 : deriv θ (σ z) = 0
    · simp [h7]
    rw [abs_mul, abs_mul, abs_of_pos hm0]
    exact mul_le_mul_of_nonneg_left (h6 h7) (abs_nonneg _)
  · have h7 := left_ne_zero_of_mul h
    refine ⟨⟨h5 h7, hx'⟩, ?_, h4 h7⟩
    rw [abs_mul, abs_of_pos hm0]
    exact mul_le_mul_of_nonneg_right h3 hm0.le

/-- The integral of a derivative with a sign. -/
theorem integral_abs_deriv_le {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (h0 : ∀ x, f' x ≤ 0)
    (h1 : ∀ x ∉ Icc a b, f' x = 0) (h2 : ∀ x, f x ∈ Icc 0 1) :
    Integrable (fun x => |f' x|) ∧ ∫ x, |f' x| ≤ 1 := by
  have h3 (x : ℝ) (hx : x ∉ Icc a b) : |f' x| = 0 := by rw [h1 x hx, abs_zero]
  refine ⟨hf'.abs.integrable_of_hasCompactSupport (.intro isCompact_Icc h3), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h3, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  simp only [abs_of_nonpos (h0 _), intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hf'.intervalIntegrable _ _)]
  linarith [(h2 a).2, (h2 b).1]

end SeibergWitten.DiscSurface
