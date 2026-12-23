/-
The kink near a cusp of a smooth family of plane curves: its tip, its double point and its
sublevel parts shrink to the cusp.
-/
import Canon.Lemmas.Reidemeister.Smooth.CuspFinger

/-!
# The kink near a cusp shrinks to the cusp

Near a nondegenerate cusp of a smooth family of plane curves `c u`, on the side of the time of
the cusp on which the finger of `Reidemeister.Smooth.exists_cusp_finger` has a kink, the tip of
the finger, its double point, and the whole part of the finger which reaches no further than a
fixed multiple of the length of the loop, lie in an arbitrarily small window of the parameter
when the time is near enough to the time of the cusp.

## Main results

* `Reidemeister.Smooth.exists_cusp_kink`: the kink near a cusp, at all scales.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet)

namespace Reidemeister.Smooth

variable {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- **The kink near a cusp.**  Let the velocity of `c e` vanish at `t₀`, with
`S = planeDet w v₂ ≠ 0` and `B = planeDet v₂ v₃ ≠ 0` (`v₂` the acceleration, `v₃` the third
derivative of `c e` at `t₀`, `w` the time derivative of the velocity).  Then there are
arbitrarily small windows `|t - t₀| < ρ` such that for every constant `K` and every `r > 0`, at
all times `u` near enough to `e` with `0 < S * B * (u - e)` the arc of `c u` in the window is a
finger with a kink within `r` of `t₀`: the coordinate `⟪v₂, ·⟫` decreases up to the tip `σ` and
increases afterwards; the tip is run through against the direction of `B`; there is exactly one
double point, at the parameters `a < σ < b`, and it is transversal; `σ`, `a`, `b` lie within `r`
of `t₀`, and so does every parameter of the window at which the coordinate `⟪v₂, ·⟫` exceeds its
value at the tip by at most `K` times the length of the loop. -/
theorem exists_cusp_kink (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ}
    (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ K : ℝ, ∀ r > 0, ∃ δ > 0, ∀ u, |u - e| < δ →
      0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
        planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u - e) →
      ∃ σ a b, t₀ - ρ < a ∧ a < σ ∧ σ < b ∧ b < t₀ + ρ ∧
        |σ - t₀| < r ∧ |a - t₀| < r ∧ |b - t₀| < r ∧
        (∀ t ∈ Ioo (t₀ - ρ) σ, inner ℝ (iteratedDeriv 2 (c e) t₀) (deriv (c u) t) < 0) ∧
        (∀ t ∈ Ioo σ (t₀ + ρ), 0 < inner ℝ (iteratedDeriv 2 (c e) t₀) (deriv (c u) t)) ∧
        planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (deriv (c u) σ) < 0 ∧
        c u a = c u b ∧
        planeDet (deriv (c u) a) (deriv (c u) b) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) < 0 ∧
        (∀ x ∈ Ioo (t₀ - ρ) (t₀ + ρ), ∀ y ∈ Ioo (t₀ - ρ) (t₀ + ρ), x < y → c u x = c u y →
          x = a ∧ y = b) ∧
        0 < inner ℝ (iteratedDeriv 2 (c e) t₀) (c u a - c u σ) ∧
        ∀ s ∈ Ioo (t₀ - ρ) (t₀ + ρ),
          inner ℝ (iteratedDeriv 2 (c e) t₀) (c u s - c u σ) ≤
            K * inner ℝ (iteratedDeriv 2 (c e) t₀) (c u a - c u σ) → |s - t₀| < r := by
  intro ρ₀ hρ₀
  obtain ⟨ρ, hρ, hρρ₀, δ₀, hδ₀, hfin⟩ := exists_cusp_finger hc h0 hnd hcusp 1 one_pos ρ₀ hρ₀
  refine ⟨ρ, hρ, hρρ₀, fun K r hr => ?_⟩
  set v₂ := iteratedDeriv 2 (c e) t₀ with hv₂
  set S := planeDet (deriv (fun u => deriv (c u) t₀) e) v₂ with hS
  set B := planeDet v₂ (iteratedDeriv 3 (c e) t₀) with hB
  have hcc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := hc
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (c p.1) p.2 := contDiff_deriv_snd hcc
  -- the two coordinates and their derivatives
  have hΞ : ∀ u t, HasDerivAt (fun t => inner ℝ v₂ (c u t)) (inner ℝ v₂ (deriv (c u) t)) t := by
    intro u t
    have h2 : ContDiff ℝ ∞ fun t => c u t := hcc.comp (contDiff_const.prodMk contDiff_id)
    exact (innerSL ℝ v₂).hasFDerivAt.comp_hasDerivAt t (h2.differentiable (by simp) t).hasDerivAt
  have hΞ' : ∀ u t, HasDerivAt (fun t => inner ℝ v₂ (deriv (c u) t))
      (inner ℝ v₂ (iteratedDeriv 2 (c u) t)) t := by
    intro u t
    have h1 : HasDerivAt (fun t => deriv (c u) t) (iteratedDeriv 2 (c u) t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h2 : ContDiff ℝ ∞ fun t => deriv (c u) t :=
        hV.comp (contDiff_const.prodMk contDiff_id)
      exact (h2.differentiable (by simp) t).hasDerivAt
    exact (innerSL ℝ v₂).hasFDerivAt.comp_hasDerivAt t h1
  have hcontu : ∀ t, Continuous fun u => inner ℝ v₂ (c u t) := fun t =>
    continuous_const.inner (hcc.continuous.comp (continuous_id.prodMk continuous_const))
  have hcontu' : ∀ t, Continuous fun u => inner ℝ v₂ (deriv (c u) t) := fun t =>
    continuous_const.inner (hV.continuous.comp (continuous_id.prodMk continuous_const))
  have hcont2 : Continuous fun p : ℝ × ℝ => inner ℝ v₂ (c p.1 p.2) :=
    continuous_const.inner hcc.continuous
  -- the velocity of the first coordinate increases on the window
  have hmono' : ∀ u, |u - e| < δ₀ →
      StrictMonoOn (fun t => inner ℝ v₂ (deriv (c u) t)) (Icc (t₀ - ρ) (t₀ + ρ)) := by
    intro u hu
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hΞ' u t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hΞ' u t).deriv]
    rw [interior_Icc] at ht
    exact (hfin u hu).2.1 t ⟨ht.1.le, ht.2.le⟩
  -- the sides of a finger with its tip at `σ`
  have hsides : ∀ u, |u - e| < δ₀ → ∀ σ ∈ Icc (t₀ - ρ) (t₀ + ρ),
      inner ℝ v₂ (deriv (c u) σ) = 0 →
      (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), t < σ → inner ℝ v₂ (deriv (c u) t) < 0) ∧
      (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), σ < t → 0 < inner ℝ v₂ (deriv (c u) t)) ∧
      StrictAntiOn (fun t => inner ℝ v₂ (c u t)) (Icc (t₀ - ρ) σ) ∧
      StrictMonoOn (fun t => inner ℝ v₂ (c u t)) (Icc σ (t₀ + ρ)) := by
    intro u hu σ hσ hσ0
    have hl : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), t < σ → inner ℝ v₂ (deriv (c u) t) < 0 := by
      intro t ht htσ
      have := hmono' u hu ht hσ htσ
      simpa [hσ0] using this
    have hr : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), σ < t → 0 < inner ℝ v₂ (deriv (c u) t) := by
      intro t ht htσ
      have := hmono' u hu hσ ht htσ
      simpa [hσ0] using this
    refine ⟨hl, hr, ?_, ?_⟩
    · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t _ => (hΞ u t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [(hΞ u t).deriv]
      rw [interior_Icc] at ht
      exact hl t ⟨ht.1.le, ht.2.le.trans hσ.2⟩ ht.2
    · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t _ => (hΞ u t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [(hΞ u t).deriv]
      rw [interior_Icc] at ht
      exact hr t ⟨hσ.1.trans ht.1.le, ht.2.le⟩ ht.1
  have he0 : |e - e| < δ₀ := by simpa using hδ₀
  have ht₀ : t₀ ∈ Icc (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
  have hz : inner ℝ v₂ (deriv (c e) t₀) = 0 := by rw [h0, inner_zero_right]
  obtain ⟨hel, her, heanti, hemono⟩ := hsides e he0 t₀ ht₀ hz
  -- the first scale: the window of radius `r' = min r ρ`
  set r' := min r ρ with hr'
  have hr'0 : 0 < r' := lt_min hr hρ
  have hr'ρ : r' ≤ ρ := min_le_right _ _
  have hdp : inner ℝ v₂ (c e t₀) < inner ℝ v₂ (c e (t₀ + r')) :=
    hemono ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hdm : inner ℝ v₂ (c e t₀) < inner ℝ v₂ (c e (t₀ - r')) :=
    heanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d > 0, d < inner ℝ v₂ (c e (t₀ + r')) - inner ℝ v₂ (c e t₀) ∧
      d < inner ℝ v₂ (c e (t₀ - r')) - inner ℝ v₂ (c e t₀) := by
    refine ⟨min (inner ℝ v₂ (c e (t₀ + r')) - inner ℝ v₂ (c e t₀))
      (inner ℝ v₂ (c e (t₀ - r')) - inner ℝ v₂ (c e t₀)) / 2, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 hdp) (sub_pos.2 hdm)
      linarith
    · have h1 := min_le_left (inner ℝ v₂ (c e (t₀ + r')) - inner ℝ v₂ (c e t₀))
        (inner ℝ v₂ (c e (t₀ - r')) - inner ℝ v₂ (c e t₀))
      have := lt_min (sub_pos.2 hdp) (sub_pos.2 hdm)
      linarith
    · have h1 := min_le_right (inner ℝ v₂ (c e (t₀ + r')) - inner ℝ v₂ (c e t₀))
        (inner ℝ v₂ (c e (t₀ - r')) - inner ℝ v₂ (c e t₀))
      have := lt_min (sub_pos.2 hdp) (sub_pos.2 hdm)
      linarith
  have hev₁ : ∀ᶠ u in 𝓝 e, d < inner ℝ v₂ (c u (t₀ + r')) - inner ℝ v₂ (c u t₀) ∧
      d < inner ℝ v₂ (c u (t₀ - r')) - inner ℝ v₂ (c u t₀) :=
    (((hcontu (t₀ + r')).sub (hcontu t₀)).continuousAt.eventually (lt_mem_nhds hd1)).and
      (((hcontu (t₀ - r')).sub (hcontu t₀)).continuousAt.eventually (lt_mem_nhds hd2))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hev₁
  -- the second scale: the first coordinate is nearly constant
  set θ := d / (2 * (|K| + 1)) with hθ
  have hK1 : 0 < |K| + 1 := by positivity
  have hθ0 : 0 < θ := by positivity
  have hev₂ : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ),
      |inner ℝ v₂ (c p.1 p.2) - inner ℝ v₂ (c e t₀)| < θ / 2 := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => |inner ℝ v₂ (c p.1 p.2) - inner ℝ v₂ (c e t₀)|)
        (e, t₀) := ((hcont2.sub continuous_const).abs).continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    simpa using half_pos hθ0
  obtain ⟨r₂', hr₂', hbox₂⟩ := exists_forall_abs_lt_of_eventually hev₂
  set r₂ := min r₂' r' with hr₂
  have hr₂0 : 0 < r₂ := lt_min hr₂' hr'0
  have hr₂r' : r₂ ≤ r' := min_le_right _ _
  have hr₂r₂' : r₂ ≤ r₂' := min_le_left _ _
  -- the tip lies in the window of radius `r₂ / 2`
  have htl : inner ℝ v₂ (deriv (c e) (t₀ - r₂ / 2)) < 0 :=
    hel _ ⟨by linarith, by linarith⟩ (by linarith)
  have htr : 0 < inner ℝ v₂ (deriv (c e) (t₀ + r₂ / 2)) :=
    her _ ⟨by linarith, by linarith⟩ (by linarith)
  have hev₃ : ∀ᶠ u in 𝓝 e, inner ℝ v₂ (deriv (c u) (t₀ - r₂ / 2)) < 0 ∧
      0 < inner ℝ v₂ (deriv (c u) (t₀ + r₂ / 2)) :=
    ((hcontu' (t₀ - r₂ / 2)).continuousAt.eventually (gt_mem_nhds htl)).and
      ((hcontu' (t₀ + r₂ / 2)).continuousAt.eventually (lt_mem_nhds htr))
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.eventually_nhds_iff.1 hev₃
  -- the double point lies in the window of radius `r₂ / 2`
  obtain ⟨ρ₄, hρ₄, hρ₄r, δ₄, hδ₄, hfin₄⟩ :=
    exists_cusp_finger hc h0 hnd hcusp 1 one_pos (r₂ / 2) (half_pos hr₂0)
  refine ⟨min (min δ₀ δ₁) (min (min r₂' δ₃) δ₄),
    lt_min (lt_min hδ₀ hδ₁) (lt_min (lt_min hr₂' hδ₃) hδ₄), fun u hu hk => ?_⟩
  have hu₀ : |u - e| < δ₀ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₁ : |u - e| < δ₁ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu₂ : |u - e| < r₂' :=
    hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₃ : |u - e| < δ₃ :=
    hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₄ : |u - e| < δ₄ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hue : u ≠ e := by
    rintro rfl
    simp at hk
  obtain ⟨hd1u, hd2u⟩ := hball₁ (show dist u e < δ₁ by rwa [Real.dist_eq])
  obtain ⟨htlu, htru⟩ := hball₃ (show dist u e < δ₃ by rwa [Real.dist_eq])
  -- the tip
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ ∈ Ioo (t₀ - r₂ / 2) (t₀ + r₂ / 2),
      inner ℝ v₂ (deriv (c u) σ) = 0 := by
    have h1 := intermediate_value_Ioo (show t₀ - r₂ / 2 ≤ t₀ + r₂ / 2 by linarith)
      (fun t _ => (hΞ' u t).continuousAt.continuousWithinAt)
    obtain ⟨σ, hσ, hσ0⟩ := h1 (show (0 : ℝ) ∈ Ioo _ _ from ⟨htlu, htru⟩)
    exact ⟨σ, hσ, hσ0⟩
  have hσI : σ ∈ Icc (t₀ - ρ) (t₀ + ρ) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨hul, hur, huanti, humono⟩ := hsides u hu₀ σ hσI hσ0
  -- the double point
  obtain ⟨a, b, ha, hab, hb, hcab, hdet, -⟩ := (hfin₄ u hu₄).2.2.2.2.2.2.2 hk
  obtain ⟨a₁, b₁, -, -, -, -, -, huniq⟩ := (hfin u hu₀).2.2.2.2.2.2.2 hk
  have haI : a ∈ Icc (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
  have hbI : b ∈ Icc (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
  obtain ⟨rfl, rfl⟩ := huniq a haI b hbI hab hcab
  have haσ : a < σ := by
    by_contra hcon
    have h1 := humono ⟨not_lt.1 hcon, haI.2⟩ ⟨(not_lt.1 hcon).trans hab.le, hbI.2⟩ hab
    simp only [hcab] at h1
    exact lt_irrefl _ h1
  have hσb : σ < b := by
    by_contra hcon
    have h1 := huanti ⟨haI.1, hab.le.trans (not_lt.1 hcon)⟩ ⟨hbI.1, not_lt.1 hcon⟩ hab
    simp only [hcab] at h1
    exact lt_irrefl _ h1
  -- the minimum of the first coordinate is at the tip
  have hmin : inner ℝ v₂ (c u σ) ≤ inner ℝ v₂ (c u t₀) := by
    rcases le_total t₀ σ with h | h
    · exact huanti.antitoneOn ⟨ht₀.1, h⟩ ⟨hσI.1, le_refl _⟩ h
    · exact humono.monotoneOn ⟨le_refl _, hσI.2⟩ ⟨h, ht₀.2⟩ h
  have hℓ0 : inner ℝ v₂ (c u σ) < inner ℝ v₂ (c u a) :=
    huanti ⟨haI.1, haσ.le⟩ ⟨hσI.1, le_refl _⟩ haσ
  -- the loop is short
  have hσr₂ : |σ - t₀| < r₂' := by
    rw [abs_lt]
    constructor <;> linarith [hσ.1, hσ.2]
  have har₂ : |a - t₀| < r₂' := by
    rw [abs_lt]
    constructor <;> linarith
  have hℓθ : inner ℝ v₂ (c u a) - inner ℝ v₂ (c u σ) < θ := by
    have h1 := abs_lt.1 (hbox₂ u a hu₂ har₂)
    have h2 := abs_lt.1 (hbox₂ u σ hu₂ hσr₂)
    linarith [h1.2, h2.1]
  have hKℓ : K * (inner ℝ v₂ (c u a) - inner ℝ v₂ (c u σ)) < d := by
    have h1 : K * (inner ℝ v₂ (c u a) - inner ℝ v₂ (c u σ)) ≤
        |K| * (inner ℝ v₂ (c u a) - inner ℝ v₂ (c u σ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
    have h2 : |K| * (inner ℝ v₂ (c u a) - inner ℝ v₂ (c u σ)) ≤ |K| * θ :=
      mul_le_mul_of_nonneg_left hℓθ.le (abs_nonneg K)
    have h3 : (|K| + 1) * θ = d / 2 := by
      rw [hθ]
      field_simp
    nlinarith
  refine ⟨σ, a, b, by linarith, haσ, hσb, by linarith, ?_, ?_, ?_,
    fun t ht => hul t ⟨ht.1.le, ht.2.le.trans hσI.2⟩ ht.2,
    fun t ht => hur t ⟨hσI.1.trans ht.1.le, ht.2.le⟩ ht.1, ?_, hcab, hdet,
    fun x hx y hy hxy h => huniq x ⟨hx.1.le, hx.2.le⟩ y ⟨hy.1.le, hy.2.le⟩ hxy h, ?_,
    fun s hs hsK => ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hσ.1, hσ.2, min_le_left r ρ]
  · rw [abs_lt]
    constructor <;> linarith [min_le_left r ρ]
  · rw [abs_lt]
    constructor <;> linarith [min_le_left r ρ]
  · have h1 := (hfin u hu₀).2.2.2.2.2.1 hue σ hσI hσ0
    have h2 : 0 < S * (u - e) * B := by
      have : S * (u - e) * B = S * B * (u - e) := by ring
      rw [this]
      exact hk
    by_contra hcon
    have h3 := mul_neg_of_neg_of_pos h1 h2
    have h4 : S * (u - e) * planeDet v₂ (deriv (c u) σ) * (S * (u - e) * B) =
        (S * (u - e)) ^ 2 * (B * planeDet v₂ (deriv (c u) σ)) := by ring
    have h5 := mul_nonneg (sq_nonneg (S * (u - e))) (not_lt.1 hcon)
    linarith
  · rw [inner_sub_right]
    linarith
  · by_contra hcon
    have hrs : r ≤ |s - t₀| := not_lt.1 hcon
    have hsρ : |s - t₀| < ρ := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hr'r : r' = r := min_eq_left (hrs.trans hsρ.le)
    rw [inner_sub_right, inner_sub_right] at hsK
    rcases le_abs.1 hrs with h | h
    · have h1 : inner ℝ v₂ (c u (t₀ + r')) ≤ inner ℝ v₂ (c u s) :=
        humono.monotoneOn ⟨by linarith [hσ.2], by linarith⟩ ⟨by linarith [hσ.2], hs.2.le⟩
          (by linarith)
      linarith only [h1, hsK, hKℓ, hd1u, hmin]
    · have h1 : inner ℝ v₂ (c u (t₀ - r')) ≤ inner ℝ v₂ (c u s) :=
        huanti.antitoneOn ⟨hs.1.le, by linarith [hσ.1]⟩ ⟨by linarith, by linarith [hσ.1]⟩
          (by linarith)
      linarith only [h1, hsK, hKℓ, hd2u, hmin]

end Reidemeister.Smooth
