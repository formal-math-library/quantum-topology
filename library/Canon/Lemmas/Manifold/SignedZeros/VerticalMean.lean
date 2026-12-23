/-
Lemmas only: maps of the upper half-plane which vanish on the real line.
-/
import Canon.Lemmas.Manifold.SignedZeros.Difference
import Canon.Lemmas.Manifold.SignedZeros.HalfPlaneBoundary
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Maps which vanish on the real line

Such a map is the height times the mean of its vertical derivative `D` below the point
(`SignedZeros.eq_smul_verticalMean`), so its number of zeros above the real line follows from the
direction of `D` on the line (`SignedZeros.exists_eventually_hasZeroNumber`).
-/

open Filter Metric Set Complex MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

/-- The mean of `D` on the segment from the real line to a point. -/
def verticalMean (D : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, D ⟨z.re, s * z.im⟩

theorem verticalMean_ofReal (D : ℂ → ℂ) (x : ℝ) : verticalMean D x = D x := by
  have h (s : ℝ) : D ⟨(x : ℂ).re, s * (x : ℂ).im⟩ = D x := by
    congr 1
    apply Complex.ext <;> simp
  rw [verticalMean, funext h]
  simp

variable {S : Set ℂ} {D D' f : ℂ → ℂ}

theorem continuousOn_below {z : ℂ} (hD : ContinuousOn D S)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, (⟨z.re, s * z.im⟩ : ℂ) ∈ S) :
    ContinuousOn (fun s : ℝ => D ⟨z.re, s * z.im⟩) (Icc 0 1) := by
  refine hD.comp (f := fun s : ℝ => (⟨z.re, s * z.im⟩ : ℂ)) ?_ hz
  have h : (fun s : ℝ => (⟨z.re, s * z.im⟩ : ℂ)) = fun s : ℝ => (z.re : ℂ) + (s * z.im : ℝ) * I := by
    funext s
    apply Complex.ext <;> simp
  rw [h]
  fun_prop

theorem norm_verticalMean_sub_le (hD : ContinuousOn D S) (hD' : ContinuousOn D' S) {z z' : ℂ}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, (⟨z.re, s * z.im⟩ : ℂ) ∈ S)
    (hz' : ∀ s ∈ Icc (0 : ℝ) 1, (⟨z'.re, s * z'.im⟩ : ℂ) ∈ S) {ε : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖D ⟨z.re, s * z.im⟩ - D' ⟨z'.re, s * z'.im⟩‖ ≤ ε) :
    ‖verticalMean D z - verticalMean D' z'‖ ≤ ε := by
  rw [verticalMean, verticalMean, ← intervalIntegral.integral_sub
    ((continuousOn_below hD hz).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_below hD' hz').intervalIntegrable_of_Icc zero_le_one)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => h s ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  exact ⟨hs.1.le, hs.2⟩

/-- A function which vanishes on the real line is the height times the mean of its derivative. -/
theorem eq_smul_verticalMean (hD : ContinuousOn D S) (hf : ContinuousOn f S) {z : ℂ}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, (⟨z.re, s * z.im⟩ : ℂ) ∈ S) (h0 : f z.re = 0)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => f ⟨z.re, y⟩) (D ⟨z.re, s * z.im⟩) (s * z.im)) :
    f z = z.im • verticalMean D z := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
    (f := fun s : ℝ => f ⟨z.re, s * z.im⟩) (f' := fun s => z.im • D ⟨z.re, s * z.im⟩) zero_le_one
    (continuousOn_below hf hz)
    (fun s hs => by
      simpa [Function.comp_def] using (hd s hs).scomp s ((hasDerivAt_id s).mul_const z.im))
    (((continuousOn_below hD hz).const_smul z.im).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_smul] at h1
  have h2 : f ⟨z.re, 0 * z.im⟩ = 0 := by
    rwa [show (z.re : ℂ) = ⟨z.re, 0 * z.im⟩ by apply Complex.ext <;> simp] at h0
  rw [verticalMean, h1, h2, sub_zero, one_mul]

variable (hS : IsCompact S) (hS' : ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, (⟨z.re, s * z.im⟩ : ℂ) ∈ S)
include hS hS'

theorem continuousOn_verticalMean (hD : ContinuousOn D S) : ContinuousOn (verticalMean D) S := by
  have hu := hS.uniformContinuousOn_of_continuous hD
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun z' hz' hd => ?_⟩
  rw [dist_eq_norm]
  refine (norm_verticalMean_sub_le hD hD (hS' _ hz') (hS' _ hz) fun s hs => ?_).trans_lt
    (half_lt_self hε)
  rw [← dist_eq_norm]
  refine (h _ (hS' _ hz' s hs) _ (hS' _ hz s hs) ?_).le
  refine lt_of_le_of_lt ?_ hd
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, sub_im]
  have h1 : (s * z'.im - s * z.im) * (s * z'.im - s * z.im) ≤
      (z'.im - z.im) * (z'.im - z.im) := by
    have h2 : s * s ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [mul_self_nonneg (z'.im - z.im)]
  linarith

variable {Λ : Type*} {l : Filter Λ} {V : Set ℂ} {m₀ : ℝ → ℂ} {ρ : ℝ} {f₀ D₀ : ℂ → ℂ}
  {F DF : Λ → ℂ → ℂ} {m : Λ → ℝ → ℂ}

omit hS in
/-- The means of uniformly convergent functions converge uniformly. -/
theorem tendstoUniformlyOn_verticalMean (hD₀ : ContinuousOn D₀ S)
    (hDF : ∀ᶠ a in l, ContinuousOn (DF a) S) (hlim : TendstoUniformlyOn DF D₀ l S) :
    TendstoUniformlyOn (fun a => verticalMean (DF a)) (verticalMean D₀) l S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hDF, Metric.tendstoUniformlyOn_iff.1 hlim _ (half_pos hε)] with a hDa ha z hz
  rw [dist_eq_norm]
  refine (norm_verticalMean_sub_le hD₀ hDa (hS' _ hz) (hS' _ hz) fun s hs => ?_).trans_lt
    (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (ha _ (hS' _ hz s hs)).le

/-- **The number of zeros above the real line** of functions which vanish on it, by the direction
of their vertical derivatives there. -/
theorem exists_eventually_hasZeroNumber (hV : IsOpen V) (hVS : V ⊆ S) (hVp : ∀ z ∈ V, 0 < z.im)
    (hρ : 0 < ρ) (hρV : ∀ x ∈ Icc (-ρ) ρ, ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → z ∈ V)
    {β : ℂ →L[ℝ] ℂ} (hβ : β.det ≠ 0) (hD₀ : ContinuousOn D₀ S)
    (hm₀ : ContinuousOn m₀ (Icc (-ρ) ρ))
    (h1 : ∀ z ∈ closure V, z ∉ V → 0 < z.im → verticalMean D₀ z ≠ 0)
    (h1' : ∀ x : ℝ, (x : ℂ) ∈ closure V → x ≠ 0 → D₀ x ≠ 0)
    (h2 : ∀ x : ℝ, x = ρ ∨ x = -ρ → 0 < x * (m₀ x).re ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • β (D₀ x) + s • m₀ x ≠ 0)
    (hDF : ∀ᶠ a in l, ContinuousOn (DF a) S ∧ ∀ z ∈ V, F a z = z.im • verticalMean (DF a) z)
    (hlim : TendstoUniformlyOn DF D₀ l S)
    (hm : ∀ᶠ a in l, ContinuousOn (m a) (Icc (-ρ) ρ))
    (hmlim : TendstoUniformlyOn m m₀ l (Icc (-ρ) ρ)) :
    ∃ K : ℤ, ∀ᶠ a in l,
      (∀ x ∈ Icc (-ρ) ρ, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • β (DF a x) + s • m a x ≠ 0) →
      ((∀ x ∈ Icc (-ρ) ρ, 0 ≤ (m a x).im → (m a x).re ≠ 0) →
        HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V (F a)
          (SignType.sign β.det * K)) ∧
      ((∀ x ∈ Icc (-ρ) ρ, 0 < (m a x).im) →
        HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V (F a)
          (SignType.sign β.det * (K - 1))) := by
  have hVD : closure V ⊆ S := closure_minimal hVS hS.isClosed
  let b := β.toContinuousLinearEquivOfDetNeZero hβ
  have hb : ∀ z, β z = 0 ↔ z = 0 := fun z => b.map_eq_zero_iff
  have hbd : ∀ z ∈ closure V, z ∉ V → (∀ x ∈ Ioo (-ρ) ρ, (x : ℂ) ≠ z) →
      β (verticalMean D₀ z) ≠ 0 := fun z hz hzV hx => by
    rw [ne_eq, hb]
    have h0 : 0 ≤ z.im := by
      have h3 := closure_mono (t := {z : ℂ | 0 < z.im}) hVp hz
      rwa [closure_setOfPred_lt_im] at h3
    rcases h0.eq_or_lt with h | h
    · have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using h)
      rw [← hzr, verticalMean_ofReal]
      refine h1' _ (hzr.symm ▸ hz) fun h3 => hx 0 ⟨by linarith, hρ⟩ ?_
      rw [← hzr, h3]
    · exact h1 z hz hzV h
  obtain ⟨K, ε, hε, hK⟩ := exists_hasZeroNumber_of_boundary (w₀ := fun z => β (verticalMean D₀ z))
    hV hVp hS hVD hρ hρV
    (β.continuous.comp_continuousOn (continuousOn_verticalMean hS hS' hD₀)) hm₀ hbd
    (fun x hx => by simpa only [verticalMean_ofReal] using h2 x hx)
  refine ⟨K, ?_⟩
  have hδ : 0 < ε / (‖β‖ + 1) := by positivity
  filter_upwards [hDF, hm, Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_verticalMean hS' hD₀ (hDF.mono fun a h => h.1) hlim) _ hδ,
    Metric.tendstoUniformlyOn_iff.1 hmlim ε hε] with a ⟨hDa, hFa⟩ hma hDclose hmclose hseg
  have h3 := hK (fun z => β (verticalMean (DF a) z)) (m a)
    (β.continuous.comp_continuousOn (continuousOn_verticalMean hS hS' hDa)) hma (fun z hz => ?_)
    (fun x hx => by rw [← dist_eq_norm, dist_comm]; exact hmclose x hx)
    (fun x hx => by simpa only [verticalMean_ofReal] using hseg x hx)
  · -- from the mean to the function
    have key : ∀ n : ℤ, HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V
        (fun z => β (verticalMean (DF a) z)) n →
        HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V (F a)
          (SignType.sign β.det * n) := fun n hn => by
      refine (isOrientedAtlas_refl.hasZeroNumber_clm_apply hn
        (B := fun z => z.im • (b.symm : ℂ →L[ℝ] ℂ)) (fun z hz => ?_) (fun z hz => ?_) ?_).congr
          fun z hz => ?_
      · exact (imCLM.contDiff.smul contDiff_const).contDiffAt
      · have h4 : (b.symm : ℂ →L[ℝ] ℂ).det * β.det = 1 := b.toLinearEquiv.det_symm_mul_det
        have h5 : (z.im • (b.symm : ℂ →L[ℝ] ℂ)).det = z.im ^ 2 * (b.symm : ℂ →L[ℝ] ℂ).det := by
          rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
            Complex.finrank_real_complex]
        have h6 := congrArg SignType.sign h4
        rw [sign_mul, sign_one] at h6
        rw [h5, sign_mul, sign_pos (pow_pos (hVp z hz) 2), one_mul]
        exact (by decide : ∀ a b : SignType, a * b = 1 → a = b) _ _ h6
      · exact sign_ne_zero.2 hβ
      · rw [hFa z hz]
        show z.im • b.symm (b _) = _
        rw [b.symm_apply_apply]
    exact ⟨fun h => key _ (h3.1 h), fun h => key _ (h3.2 h)⟩
  · rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
    refine (β.le_opNorm _).trans_lt ?_
    have h4 := hDclose z hz
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h4
    nlinarith [norm_nonneg (verticalMean D₀ z - verticalMean (DF a) z)]

end SignedZeros
