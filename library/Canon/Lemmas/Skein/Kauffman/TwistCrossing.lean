/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.TwistDensity
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.ComponentCount

/-!
# The twist density at a crossing in standard position

Inside the box of a crossing in standard position the bands are the two bands of the standard
crossing, which are swept by horizontal segments orthogonal to their cores.  So the twist density
of the bands vanishes at every point of a core that lies in the box.

## Main results

* `Skein.KauffmanSphere.fderiv_apply_eq_zero_of_eventually_const`: a coordinate of a directional
  derivative vanishes if the coordinate is constant along the line.
* `Skein.KauffmanSphere.IsStandardCrossing.eventually_eq_strip`: near a point of a core in the
  box, the band is one of the two bands of the standard crossing, run through at constant speed.
* `Skein.KauffmanSphere.IsStandardCrossing.twistDensity_eq_zero_of_mem_box`: the twist density
  vanishes at the points of the cores in the box.
-/

open scoped Manifold ContDiff Topology InnerProductSpace

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- A coordinate of the derivative of a map of the plane into `ℝ³` in a direction vanishes if
this coordinate of the map is constant along the line in this direction. -/
theorem fderiv_apply_eq_zero_of_eventually_const {β : ℝ × ℝ → E3} {x v : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β x) (j : Fin 3)
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), β (x + r • v) j = β x j) : fderiv ℝ β x v j = 0 := by
  have hline : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : x + (0 : ℝ) • v = x := by simp
  have hβ' : HasFDerivAt β (fderiv ℝ β x) (x + (0 : ℝ) • v) := by
    rw [hx]
    exact hβ.hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => β (x + r • v)) (fderiv ℝ β x v) 0 :=
    hβ'.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun r : ℝ => β (x + r • v) j) (fderiv ℝ β x v j) 0 :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun r : ℝ => β (x + r • v) j) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (β x j)).congr_of_eventuallyEq h
  exact h2.unique h3

namespace IsStandardCrossing

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n}
  {q₀ : E3} {ε η : ℝ}

/-- Near a point of the core of a band which is the point of parameter `t`, with `|t| < 3`, of
the core of a band `σ` of a standard picture seen through a chart, the band is the band `σ` run
through at constant speed. -/
theorem eventually_eq_of_isCrossStrip (hb : IsBandFamily 𝓘(ℝ, E3) b) {φ : E3 → E3}
    {σ : ℝ × ℝ → E3} (hσ : IsCrossStrip b φ σ) {i : Fin n} {s t : ℝ} (ht : |t| < 3)
    (h : b i (s, 0) = φ (σ (t, 0))) :
    ∃ c e : ℝ, c ≠ 0 ∧ |e| = 1 ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = φ (σ ((q.1 - s) / c + t, e * q.2)) := by
  obtain ⟨i₀, t₀, c, e, hc, he, hstrip⟩ := hσ
  have ht' : t ∈ Set.Icc (-3 : ℝ) 3 := by
    rw [abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have h0 := hstrip t ht' 0 ⟨by norm_num, by norm_num⟩
  rw [mul_zero, ← h] at h0
  obtain ⟨rfl, -, k, hk⟩ := hb.2.2.2.1 i₀ i _ _ _ _ (by simp) (by simp) h0
  have hee : e * e = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 he with h' | h' <;> rw [h'] <;> norm_num
  refine ⟨c, e, hc, he, ?_⟩
  have hcont1 : ContinuousAt (fun q : ℝ × ℝ => |(q.1 - s) / c + t|) (s, 0) := by fun_prop
  have hcont2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (s, 0) := by fun_prop
  have hev1 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), |(q.1 - s) / c + t| < 3 :=
    hcont1.eventually (gt_mem_nhds (by simpa using ht))
  have hev2 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), |q.2| < 1 :=
    hcont2.eventually (gt_mem_nhds (by simp))
  filter_upwards [hev1, hev2] with q hq1 hq2
  have hτ : (q.1 - s) / c + t ∈ Set.Icc (-3 : ℝ) 3 := by
    rw [abs_lt] at hq1
    exact ⟨hq1.1.le, hq1.2.le⟩
  have hu : e * q.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : |e * q.2| < 1 := by rwa [abs_mul, he, one_mul]
    rw [abs_lt] at h1
    exact ⟨h1.1.le, h1.2.le⟩
  have h2 := hstrip _ hτ _ hu
  rw [← h2]
  have e1 : t₀ + c * ((q.1 - s) / c + t) = q.1 + ((-k : ℤ) : ℝ) := by
    push_cast
    field_simp
    linarith
  have e2 : e * (e * q.2) = q.2 := by rw [← mul_assoc, hee, one_mul]
  rw [e1, e2, hb.apply_add_int]

/-- **Near a point of a core in the box, the band is a band of the standard crossing**, run
through at constant speed: the upper band `(t, s / 4, hill t)` or the lower band
`(s / 4, t, -hill t)`, seen through the chart. -/
theorem eventually_eq_strip (hs : IsStandardCrossing b hb D q₀ ε η) {i : Fin n} {s : ℝ}
    (h : b i (s, 0) ∈ boxChart q₀ ε η '' crossBox) :
    ∃ t c e : ℝ, c ≠ 0 ∧ |e| = 1 ∧
      ((∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b i q = boxChart q₀ ε η (overStrip ((q.1 - s) / c + t, e * q.2))) ∨
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b i q = boxChart q₀ ε η (underStrip ((q.1 - s) / c + t, e * q.2))) := by
  obtain ⟨t, ht, h1 | h1⟩ := hs.core_mem_box h
  · have h2 : b i (s, 0) = boxChart q₀ ε η (overStrip (t, 0)) := by
      rw [h1, overStrip]
      simp
    obtain ⟨c, e, hc, he, hev⟩ := eventually_eq_of_isCrossStrip hb hs.cross_over
      (lt_of_le_of_lt ht (by norm_num)) h2
    exact ⟨t, c, e, hc, he, Or.inl hev⟩
  · have h2 : b i (s, 0) = boxChart q₀ ε η (underStrip (t, 0)) := by
      rw [h1, underStrip]
      simp
    obtain ⟨c, e, hc, he, hev⟩ := eventually_eq_of_isCrossStrip hb hs.cross_under
      (lt_of_le_of_lt ht (by norm_num)) h2
    exact ⟨t, c, e, hc, he, Or.inr hev⟩

/-- **The twist density vanishes in the box of a crossing in standard position**: at every point
of a core of the bands which lies in the box. -/
theorem twistDensity_eq_zero_of_mem_box (hs : IsStandardCrossing b hb D q₀ ε η) {i : Fin n}
    {s : ℝ} (h : b i (s, 0) ∈ boxChart q₀ ε η '' crossBox) : twistDensity (b i) s = 0 := by
  have hd : Differentiable ℝ (b i) := ((isBandFamily_iff_fderiv.1 hb).1 i).differentiable (by simp)
  have hcont : Continuous fun s' : ℝ => ((s', 0) : ℝ × ℝ) := by fun_prop
  have hline : ∀ (x v : ℝ × ℝ), Filter.Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    intro x v
    have hc : Continuous fun r : ℝ => x + r • v := by fun_prop
    simpa using hc.tendsto 0
  refine twistDensity_eq_zero_of_horizontal ?_
  obtain ⟨t, c, e, hc, he, hev | hev⟩ := hs.eventually_eq_strip h
  · filter_upwards [(hcont.tendsto s).eventually hev.eventually_nhds] with s' hs'
    have hself := hs'.self_of_nhds
    have h2 : fderiv ℝ (b i) (s', 0) (0, 1) 2 = 0 := by
      refine fderiv_apply_eq_zero_of_eventually_const (hd _) 2 ?_
      filter_upwards [(hline (s', 0) (0, 1)).eventually hs'] with r hr
      rw [hr, hself]
      simp [boxChart, overStrip]
    have h0 : fderiv ℝ (b i) (s', 0) (0, 1) 0 = 0 := by
      refine fderiv_apply_eq_zero_of_eventually_const (hd _) 0 ?_
      filter_upwards [(hline (s', 0) (0, 1)).eventually hs'] with r hr
      rw [hr, hself]
      simp [boxChart, overStrip]
    have h1 : fderiv ℝ (b i) (s', 0) (1, 0) 1 = 0 := by
      refine fderiv_apply_eq_zero_of_eventually_const (hd _) 1 ?_
      filter_upwards [(hline (s', 0) (1, 0)).eventually hs'] with r hr
      rw [hr, hself]
      simp [boxChart, overStrip]
    refine ⟨h2, ?_⟩
    rw [Knot.inner_eq_three, h2, h0, h1]
    ring
  · filter_upwards [(hcont.tendsto s).eventually hev.eventually_nhds] with s' hs'
    have hself := hs'.self_of_nhds
    have h2 : fderiv ℝ (b i) (s', 0) (0, 1) 2 = 0 := by
      refine fderiv_apply_eq_zero_of_eventually_const (hd _) 2 ?_
      filter_upwards [(hline (s', 0) (0, 1)).eventually hs'] with r hr
      rw [hr, hself]
      simp [boxChart, underStrip]
    have h1 : fderiv ℝ (b i) (s', 0) (0, 1) 1 = 0 := by
      refine fderiv_apply_eq_zero_of_eventually_const (hd _) 1 ?_
      filter_upwards [(hline (s', 0) (0, 1)).eventually hs'] with r hr
      rw [hr, hself]
      simp [boxChart, underStrip]
    have h0 : fderiv ℝ (b i) (s', 0) (1, 0) 0 = 0 := by
      refine fderiv_apply_eq_zero_of_eventually_const (hd _) 0 ?_
      filter_upwards [(hline (s', 0) (1, 0)).eventually hs'] with r hr
      rw [hr, hself]
      simp [boxChart, underStrip]
    refine ⟨h2, ?_⟩
    rw [Knot.inner_eq_three, h2, h0, h1]
    ring

end IsStandardCrossing

end KauffmanSphere

end Skein
