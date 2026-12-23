/-
A map of the plane which squeezes a half plane into a thin strip.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Segment
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Squeezing a half plane into a thin strip

For a vertical line `x = m` and `η > 0` there is a smooth injective map of the plane with
invertible differential which is the identity on the half plane `x ≤ m - η`, carries the strip
`m - η ≤ x ≤ m + 1` into the strip `m - η ≤ x < m`, and contracts the second coordinate towards
a given height, on the half plane `x ≥ m` by a given factor.

The map is `(x, y) ↦ (τ x, μ + σ x * (y - μ))`, where `τ` and `σ` are rescalings of two
functions of one variable built from `Real.smoothTransition`:

* `Skein.Punctured.exists_squeeze_profile`: a smooth function with positive derivative which is
  the identity on the nonpositive numbers and has slope `ε` beyond `1 / 4`;
* `Skein.Punctured.exists_squeeze_scale`: a smooth function with values in `(0, 1]` which is
  `1` on the nonpositive numbers and a given constant beyond `1`.

The main result is `Skein.Punctured.exists_squeeze`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Punctured

/-- The derivative of the smooth transition function vanishes beyond `1`. -/
theorem deriv_smoothTransition_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le hs.le
  rw [h.deriv_eq, deriv_const]

/-- A smooth function of one variable with positive derivative which is the identity on the
nonpositive numbers and which on the nonnegative numbers stays between `0` and
`1 / 4 + ε * u`. -/
theorem exists_squeeze_profile {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ u, 0 < deriv g u) ∧ (∀ u, u ≤ 0 → g u = u) ∧
      ∀ u, 0 ≤ u → 0 ≤ g u ∧ g u ≤ 1 / 4 + ε * u := by
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun u => u + Real.smoothTransition (4 * u) * (1 / 4 - (1 - ε) * u), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro u
    have hle : Real.smoothTransition (4 * u) ≤ 1 := Real.smoothTransition.le_one _
    have hd0 : 0 ≤ deriv Real.smoothTransition (4 * u) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hψd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 * u)) (4 * u) :=
      (hψ.differentiable (by simp) (4 * u)).hasDerivAt
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 u :=
      ((hasDerivAt_id' u).const_mul (4 : ℝ)).congr_deriv (mul_one 4)
    have h1 : HasDerivAt (fun u => Real.smoothTransition (4 * u))
        (deriv Real.smoothTransition (4 * u) * 4) u := hψd.comp u h4
    have h2 : HasDerivAt (fun u : ℝ => 1 / 4 - (1 - ε) * u) (-(1 - ε)) u :=
      (((hasDerivAt_id' u).const_mul (1 - ε)).const_sub (1 / 4)).congr_deriv (by ring)
    have h3 := (hasDerivAt_id u).add (h1.mul h2)
    have key : 0 ≤ deriv Real.smoothTransition (4 * u) * 4 * (1 / 4 - (1 - ε) * u) := by
      rcases le_or_gt u (1 / 4) with hu | hu
      · have h5 : 0 ≤ 1 / 4 - (1 - ε) * u := by
          rcases le_or_gt u 0 with h0 | h0
          · nlinarith
          · nlinarith
        positivity
      · rw [deriv_smoothTransition_of_one_lt (by linarith)]
        simp
    have h6 : deriv (fun u => u + Real.smoothTransition (4 * u) * (1 / 4 - (1 - ε) * u)) u =
        1 + (deriv Real.smoothTransition (4 * u) * 4 * (1 / 4 - (1 - ε) * u) +
          Real.smoothTransition (4 * u) * -(1 - ε)) := h3.deriv
    rw [h6]
    nlinarith
  · intro u hu
    simp [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * u ≤ 0)]
  · intro u hu
    have hle : Real.smoothTransition (4 * u) ≤ 1 := Real.smoothTransition.le_one _
    have hnn : 0 ≤ Real.smoothTransition (4 * u) := Real.smoothTransition.nonneg _
    constructor
    · nlinarith [mul_nonneg hnn hu, mul_nonneg (sub_nonneg.2 hle) hu,
        mul_nonneg hnn (mul_nonneg hε.le hu)]
    · rcases le_or_gt u (1 / 4) with h | h
      · have h5 : 0 ≤ 1 / 4 - (1 - ε) * u := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 hle) h5]
      · have h5 : Real.smoothTransition (4 * u) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        simp only [h5]
        linarith

/-- A smooth function of one variable with values in `(0, 1]` which is `1` on the nonpositive
numbers and equal to a given `σ₁ ∈ (0, 1]` beyond `1`. -/
theorem exists_squeeze_scale {σ₁ : ℝ} (h0 : 0 < σ₁) (h1 : σ₁ ≤ 1) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ u, 0 < s u) ∧ (∀ u, s u ≤ 1) ∧ (∀ u, u ≤ 0 → s u = 1) ∧
      ∀ u, 1 ≤ u → s u = σ₁ := by
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun u => 1 - (1 - σ₁) * Real.smoothTransition u, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro u
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (Real.smoothTransition.le_one u))]
  · intro u
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.smoothTransition.nonneg u)]
  · intro u hu
    simp [Real.smoothTransition.zero_of_nonpos hu]
  · intro u hu
    simp [Real.smoothTransition.one_of_one_le hu]

/-- **The squeeze.**  For real numbers `m`, `μ`, `η > 0` and `σ₀ > 0` there is a smooth injective
map `T` of the plane, with injective differential at every point, which is the identity on the
half plane `x ≤ m - η`, carries the strip `m - η ≤ x ≤ m + 1` into the strip `m - η ≤ x < m`,
moves the second coordinate of every point towards `μ`, and for the points of the half plane
`m ≤ x` contracts its distance to `μ` by the factor `σ₀` at least. -/
theorem exists_squeeze (m μ : ℝ) {η σ₀ : ℝ} (hη : 0 < η) (hσ₀ : 0 < σ₀) :
    ∃ T : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ T ∧ Function.Injective T ∧
      (∀ z v, v ≠ 0 → fderiv ℝ T z v ≠ 0) ∧
      (∀ z, z.1 ≤ m - η → T z = z) ∧
      (∀ z, m - η ≤ z.1 → z.1 ≤ m + 1 → m - η ≤ (T z).1 ∧ (T z).1 < m) ∧
      (∀ z, (T z).2 ∈ uIcc μ z.2) ∧
      ∀ z, m ≤ z.1 → |(T z).2 - μ| ≤ σ₀ * |z.2 - μ| := by
  have hε : 0 < η / (4 * (1 + η)) := by positivity
  have hε1 : η / (4 * (1 + η)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨g, hg, hg', hg0, hgb⟩ := exists_squeeze_profile hε hε1
  obtain ⟨s, hs, hspos, hsle, hs0, hs1⟩ :=
    exists_squeeze_scale (lt_min hσ₀ (by norm_num : (0 : ℝ) < 1 / 2))
      ((min_le_right σ₀ (1 / 2)).trans (by norm_num))
  have hτs : ContDiff ℝ ∞ fun x : ℝ => m - η + η * g ((x - (m - η)) / η) := by fun_prop
  have hσs : ContDiff ℝ ∞ fun x : ℝ => s ((x - (m - η)) / η) := by fun_prop
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hτd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m - η + η * g ((x - (m - η)) / η))
      (η * (deriv g ((x - (m - η)) / η) * (1 / η))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (x - (m - η)) / η) (1 / η) x :=
      ((hasDerivAt_id x).sub_const (m - η)).div_const η
    have h2 : HasDerivAt (fun x : ℝ => g ((x - (m - η)) / η))
        (deriv g ((x - (m - η)) / η) * (1 / η)) x := (hgd _).hasDerivAt.comp x h1
    exact (h2.const_mul η).const_add (m - η)
  have hτpos : ∀ x : ℝ, 0 < η * (deriv g ((x - (m - η)) / η) * (1 / η)) := by
    intro x
    have := hg' ((x - (m - η)) / η)
    positivity
  have hτmono : StrictMono fun x : ℝ => m - η + η * g ((x - (m - η)) / η) :=
    strictMono_of_deriv_pos fun x => by
      rw [(hτd x).deriv]
      exact hτpos x
  have hσd : Differentiable ℝ fun x : ℝ => s ((x - (m - η)) / η) := hσs.differentiable (by simp)
  refine ⟨fun z => (m - η + η * g ((z.1 - (m - η)) / η),
    μ + s ((z.1 - (m - η)) / η) * (z.2 - μ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro z z' h
    have h1 : z.1 = z'.1 := hτmono.injective (congrArg Prod.fst h)
    have h2 := congrArg Prod.snd h
    simp only [h1, add_right_inj] at h2
    have h3 : z.2 - μ = z'.2 - μ := mul_left_cancel₀ (hspos _).ne' h2
    exact Prod.ext h1 (by linarith)
  · intro z v hv h0
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => m - η + η * g ((z.1 - (m - η)) / η))
        ((η * (deriv g ((z.1 - (m - η)) / η) * (1 / η))) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (hτd z.1).comp_hasFDerivAt z hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => s ((z.1 - (m - η)) / η))
        ((deriv (fun x : ℝ => s ((x - (m - η)) / η)) z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (hσd z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
    have h3 : HasFDerivAt (fun z : ℝ × ℝ => z.2 - μ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd.sub_const μ
    have h4 : HasFDerivAt (fun z : ℝ × ℝ => μ + s ((z.1 - (m - η)) / η) * (z.2 - μ))
        (s ((z.1 - (m - η)) / η) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (z.2 - μ) • deriv (fun x : ℝ => s ((x - (m - η)) / η)) z.1 •
            ContinuousLinearMap.fst ℝ ℝ ℝ) z := (h2.mul h3).const_add μ
    have h5 : fderiv ℝ (fun z : ℝ × ℝ => (m - η + η * g ((z.1 - (m - η)) / η),
        μ + s ((z.1 - (m - η)) / η) * (z.2 - μ))) z = _ := (h1.prodMk h4).fderiv
    rw [h5] at h0
    have h6 := congrArg Prod.fst h0
    have h7 := congrArg Prod.snd h0
    simp only [ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_zero, Prod.snd_zero,
      smul_eq_mul] at h6 h7
    have h8 : v.1 = 0 := by
      rcases mul_eq_zero.1 h6 with h | h
      · exact absurd h (hτpos z.1).ne'
      · exact h
    rw [h8] at h7
    simp only [mul_zero, add_zero] at h7
    have h9 : v.2 = 0 := by
      rcases mul_eq_zero.1 h7 with h | h
      · exact absurd h (hspos _).ne'
      · exact h
    exact hv (Prod.ext h8 h9)
  · intro z hz
    have hu : (z.1 - (m - η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    refine Prod.ext ?_ ?_
    · simp only [hg0 _ hu]
      field_simp
      ring
    · simp only [hs0 _ hu]
      ring
  · intro z hz1 hz2
    have hu : 0 ≤ (z.1 - (m - η)) / η := div_nonneg (by linarith) hη.le
    obtain ⟨hb1, hb2⟩ := hgb _ hu
    have h1 : η / (4 * (1 + η)) * ((z.1 - (m - η)) / η) ≤ 1 / 4 := by
      have h2 : η / (4 * (1 + η)) * ((z.1 - (m - η)) / η) = (z.1 - (m - η)) / (4 * (1 + η)) := by
        field_simp
      rw [h2, div_le_iff₀ (by positivity)]
      linarith
    constructor
    · simp only
      nlinarith [mul_nonneg hη.le hb1]
    · simp only
      nlinarith [mul_nonneg hη.le hb1]
  · intro z
    have hp := hspos ((z.1 - (m - η)) / η)
    have hl := hsle ((z.1 - (m - η)) / η)
    rw [mem_uIcc]
    rcases le_total μ z.2 with h | h
    · left
      constructor
      · simp only
        nlinarith
      · simp only
        nlinarith
    · right
      constructor
      · simp only
        nlinarith
      · simp only
        nlinarith
  · intro z hz
    have hu : 1 ≤ (z.1 - (m - η)) / η := by
      rw [one_le_div hη]
      linarith
    simp only [hs1 _ hu, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (lt_min hσ₀ (by norm_num : (0 : ℝ) < 1 / 2))]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)

end Skein.Punctured
