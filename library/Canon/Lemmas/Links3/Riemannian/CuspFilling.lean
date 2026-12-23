/-
Warping functions of solid tori that fill cusps.
-/
import Canon.Lemmas.Links3.Riemannian.ConvexInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Warping functions of solid tori that fill cusps

* `Published3.Riemannian.exists_fillingProfile`: for every cone angle `c` at the core and every
  length `ℓ₁ > c` of the meridians at the boundary there are warping functions.
* `Published3.Riemannian.isCompact_image_cylinder`: the image of cylindrical coordinates is compact.
-/

open Set Filter Topology
open scoped ContDiff

namespace Published3.Riemannian

/-- A function that is strictly convex to the right of `a`, and neither negative nor decreasing at
`a`, is positive and increasing there. -/
theorem pos_of_deriv2_pos {u : ℝ → ℝ} {a b : ℝ} (hu : ContDiff ℝ ∞ u) (h0 : 0 ≤ u a)
    (h1 : 0 ≤ deriv u a) (h2 : ∀ t ∈ Ioc a b, 0 < deriv (deriv u) t) {t : ℝ} (ht : t ∈ Ioc a b) :
    0 < u t ∧ 0 < deriv u t := by
  have key {w : ℝ → ℝ} (hw : Continuous w) (h0 : 0 ≤ w a) (hd : ∀ t ∈ Ioc a b, 0 < deriv w t)
      {t : ℝ} (ht : t ∈ Ioc a b) : 0 < w t := by
    refine h0.trans_lt (strictMonoOn_of_deriv_pos (convex_Icc a b) hw.continuousOn (fun s hs => ?_)
      ⟨le_rfl, ht.1.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1)
    rw [interior_Icc] at hs
    exact hd s ⟨hs.1, hs.2.le⟩
  have h3 {t : ℝ} (ht : t ∈ Ioc a b) := key (hu.continuous_deriv (by simp)) h1 h2 ht
  exact ⟨key hu.continuous h0 (fun t ht => h3 ht) ht, h3 ht⟩

/-- For every cone angle `c` at the core, every length `ℓ₁ > c` of the meridians at the boundary and
every length `ℓ₂` there are smooth functions `f` and `h` such that the metric
`dr² + f(r)² dμ² + h(r)² dλ²` is hyperbolic near the core, is the metric of a cusp near the boundary
and has negative curvature. -/
theorem exists_fillingProfile {c ℓ₁ ℓ₂ : ℝ} (hc : 0 < c) (hℓ₁ : c < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    ∃ (r₀ : ℝ) (f h : ℝ → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧
      (∀ r ∈ Ioc r₀ 0, 0 < f r ∧ 0 < h r) ∧ r₀ < 0 ∧
      (∃ b > 0, ∀ᶠ r in 𝓝 r₀, f r = c * Real.sinh (r - r₀) ∧ h r = b * Real.cosh (r - r₀)) ∧
      (∀ᶠ r in 𝓝 0, f r = ℓ₁ * Real.exp r ∧ h r = ℓ₂ * Real.exp r) ∧
      (∀ r ∈ Ioc r₀ 0, 0 < deriv f r ∧ 0 < deriv (deriv f) r) ∧
      ∀ r ∈ Ioc r₀ 0, 0 < deriv h r ∧ 0 < deriv (deriv h) r := by
  obtain ⟨R, hR, hRc⟩ := exists_between ((one_lt_div hc).2 hℓ₁)
  rw [lt_div_iff₀ hc] at hRc
  have hR0 : -R < 0 := by linarith
  have hℓ : 0 < ℓ₁ := hc.trans hℓ₁
  have hs : ContDiff ℝ ∞ fun r : ℝ => r - -R := contDiff_id.sub contDiff_const
  have d1 (k : ℝ) : deriv (fun r => k * Real.sinh (r - -R)) = fun r => k * Real.cosh (r - -R) :=
    funext fun r => by simp
  have d2 (k : ℝ) : deriv (fun r => k * Real.cosh (r - -R)) = fun r => k * Real.sinh (r - -R) :=
    funext fun r => by simp
  have d3 (k : ℝ) : deriv (fun r => k * Real.exp r) = fun r => k * Real.exp r :=
    funext fun r => by simp
  have hexp (k : ℝ) : ContDiff ℝ ∞ fun r => k * Real.exp r := contDiff_const.mul Real.contDiff_exp
  obtain ⟨f, hf, hfa, hfb, hf2⟩ := exists_convexInterpolation hR0
    (u := fun r => c * Real.sinh (r - -R)) (v := fun r => ℓ₁ * Real.exp r)
    (contDiff_const.mul hs.sinh) (hexp ℓ₁)
    (fun t ht => by
      rw [d1, d2]
      exact mul_pos hc (Real.sinh_pos_iff.2 (by linarith [ht.1])))
    (fun t _ => by
      rw [d3, d3]
      positivity)
    (by
      simp only [d1, sub_self, Real.cosh_zero, Real.sinh_zero, Real.exp_zero]
      linarith)
    (by
      simp only [d3, sub_self, Real.sinh_zero, Real.exp_zero]
      nlinarith)
  obtain ⟨h, hh, hha, hhb, hh2⟩ := exists_convexInterpolation hR0
    (u := fun r => ℓ₂ / 2 * Real.cosh (r - -R)) (v := fun r => ℓ₂ * Real.exp r)
    (contDiff_const.mul hs.cosh) (hexp ℓ₂)
    (fun t _ => by
      rw [d2, d1]
      exact mul_pos (half_pos hℓ₂) (Real.cosh_pos _))
    (fun t _ => by
      rw [d3, d3]
      positivity)
    (by
      simp only [d2, sub_self, Real.cosh_zero, Real.sinh_zero, Real.exp_zero]
      linarith)
    (by
      simp only [d3, sub_self, Real.cosh_zero, Real.exp_zero]
      nlinarith)
  have hfp {t : ℝ} (ht : t ∈ Ioc (-R) 0) := pos_of_deriv2_pos hf
    (by simp [hfa.self_of_nhds]) (by
      rw [hfa.deriv_eq, d1]
      exact (mul_pos hc (Real.cosh_pos _)).le) hf2 ht
  have hhp {t : ℝ} (ht : t ∈ Ioc (-R) 0) := pos_of_deriv2_pos hh
    (by simpa [hha.self_of_nhds] using (half_pos hℓ₂).le) (by
      rw [hha.deriv_eq, d2]
      simp) hh2 ht
  exact ⟨-R, f, h, hf, hh, fun r hr => ⟨(hfp hr).1, (hhp hr).1⟩, hR0,
    ⟨ℓ₂ / 2, half_pos hℓ₂, hfa.and hha⟩, hfb.and hhb, fun r hr => ⟨(hfp hr).2, hf2 r hr⟩,
    fun r hr => ⟨(hhp hr).2, hh2 r hr⟩⟩

/-- The image of cylindrical coordinates is compact. -/
theorem isCompact_image_cylinder {N : Type*} [TopologicalSpace N] {r₀ θ : ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → N} (hT : ContinuousOn T {y | y 0 ∈ Icc r₀ 0})
    (hper : ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ∈ Icc r₀ 0 → ∀ m n : ℤ,
      T !₂[y 0, y 1 + m + n * θ, y 2 + n] = T y) : IsCompact (T '' {y | y 0 ∈ Icc r₀ 0}) := by
  have hB : IsCompact (WithLp.toLp 2 '' Icc ![r₀, 0, 0] ![0, 1, 1]) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hsub : WithLp.toLp 2 '' Icc ![r₀, 0, 0] ![0, 1, 1] ⊆
      {y : EuclideanSpace ℝ (Fin 3) | y 0 ∈ Icc r₀ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1 0, hz.2 0⟩
  convert hB.image_of_continuousOn (hT.mono hsub) using 1
  refine (image_mono hsub).antisymm' ?_
  rintro _ ⟨y, hy, rfl⟩
  set n : ℤ := -⌊y 2⌋ with hn
  set m : ℤ := -⌊y 1 + n * θ⌋ with hm
  have e1 : y 1 + m + n * θ = Int.fract (y 1 + n * θ) := by
    rw [Int.fract, hm]
    push_cast
    ring
  have e2 : y 2 + n = Int.fract (y 2) := by
    rw [Int.fract, hn]
    push_cast
    ring
  refine ⟨!₂[y 0, y 1 + m + n * θ, y 2 + n], ⟨![y 0, y 1 + m + n * θ, y 2 + n], ⟨?_, ?_⟩, rfl⟩,
    hper y hy m n⟩
  · intro i
    fin_cases i
    exacts [hy.1, e1 ▸ Int.fract_nonneg _, e2 ▸ Int.fract_nonneg _]
  · intro i
    fin_cases i
    exacts [hy.2, e1 ▸ (Int.fract_lt_one _).le, e2 ▸ (Int.fract_lt_one _).le]

end Published3.Riemannian
