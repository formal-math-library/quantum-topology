/-
The local sign of an injective continuous map of the plane is locally constant.
-/
import Canon.Lemmas.Topology.PlanarSign

/-!
# The local sign of a planar map is locally constant

An injective continuous map of an open set of the plane that preserves orientation at a point
preserves orientation at all nearby points: the loops `u ↦ g (p + r u) - g p`, with the centre `p`
moving from one point to the other, never vanish, so their winding numbers agree.  With the
dichotomy between the map and its complex conjugate this shows that the local sign
`Complex.localSign` is locally constant.

## Main results

* `Complex.eventually_isOrientationPreservingAt`: preserving orientation is an open condition for
  injective continuous maps of open sets of the plane.
* `Complex.eventually_localSign_eq`: the local sign is locally constant.
-/

open Metric Filter Topology ComplexConjugate

noncomputable section

namespace Complex

/-- **Preserving orientation is an open condition.** If an injective continuous map of an open
set of the plane preserves orientation at a point, it preserves orientation at all nearby
points. -/
theorem eventually_isOrientationPreservingAt {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : Set.InjOn g U) {x : ℂ} (hx : x ∈ U)
    (h : IsOrientationPreservingAt g x) : ∀ᶠ y in 𝓝 x, IsOrientationPreservingAt g y := by
  obtain ⟨ε, hε, -, -, hwind⟩ := isOrientationPreservingAt_iff.1 h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  -- a radius `r` below `ε` with the disc of radius `3 r` around `x` inside `U`
  set r : ℝ := min ε δ / 4 with hrdef
  have hr : 0 < r := by positivity
  have hrε : r < ε := by
    have := min_le_left ε δ
    rw [hrdef]
    linarith [lt_min hε hδ]
  have hrδ : 3 * r < δ := by
    have := min_le_right ε δ
    rw [hrdef]
    linarith [lt_min hε hδ]
  obtain ⟨f, hf, hhom⟩ := hwind r hr hrε
  have hnorm : ∀ w : ℂ, w ≠ 0 → w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun w hw =>
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)])
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hyx : dist y x < r := mem_ball.1 hy
  -- the centres `p t` of the circles, moving from `y` to `x`
  let p : unitInterval → ℂ := fun t => y + (t : ℝ) • (x - y)
  have hp : Continuous p := by fun_prop
  have hpx : ∀ t : unitInterval, dist (p t) x < r := fun t => by
    have e : p t - x = ((1 - (t : ℝ) : ℝ) : ℂ) * (y - x) := by
      simp only [p, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
      ← dist_eq_norm]
    calc (1 - (t : ℝ)) * dist y x ≤ 1 * dist y x :=
          mul_le_mul_of_nonneg_right (by linarith [t.2.1]) dist_nonneg
      _ < r := by rwa [one_mul]
  have hpU : ∀ t : unitInterval, p t ∈ U := fun t =>
    hball (mem_ball.2 ((hpx t).trans (by linarith)))
  have hqU : ∀ (t : unitInterval) (u : Circle), p t + r * u ∈ U := fun t u => by
    refine hball (mem_ball.2 ?_)
    have h1 : dist (p t + r * u) x ≤ dist (p t) x + r := by
      rw [dist_eq_norm, dist_eq_norm]
      have e : p t + r * u - x = (p t - x) + r * u := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add_right (le_of_eq ?_) _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
    linarith [hpx t]
  have hne : ∀ (t : unitInterval) (u : Circle), g (p t + r * u) - g (p t) ≠ 0 := fun t u h0 => by
    have h1 := hi (hqU t u) (hpU t) (sub_eq_zero.1 h0)
    have h2 : (r : ℂ) * u = 0 := by simpa using h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hr.ne' (Complex.ofReal_eq_zero.1 h3)
    · exact u.coe_ne_zero h3
  -- the loops and their directions
  let L : unitInterval × Circle → ℂ := fun q => g (p q.1 + r * q.2) - g (p q.1)
  have hL : Continuous L := by
    refine Continuous.sub ?_ ?_
    · exact hc.comp_continuous (by fun_prop) fun q => hqU q.1 q.2
    · exact hc.comp_continuous (by fun_prop) fun q => hpU q.1
  let H : unitInterval × Circle → Circle := fun q => ⟨L q / (‖L q‖ : ℂ), hnorm _ (hne q.1 q.2)⟩
  have hH : Continuous H :=
    Continuous.subtype_mk (hL.div (Complex.continuous_ofReal.comp hL.norm) fun q =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne q.1 q.2))) _
  have hp0 : p 0 = y := by simp [p]
  have hp1 : p 1 = x := by simp [p]
  -- the direction of the loop around `y`
  let f' : C(Circle, Circle) := ⟨fun u => H (0, u), hH.comp (Continuous.prodMk_right 0)⟩
  have hf' : ∀ u : Circle, g (y + r * u) - g y = ‖g (y + r * u) - g y‖ * f' u := fun u => by
    have h0 := hne 0 u
    rw [hp0] at h0
    show g (y + r * u) - g y = ‖g (y + r * u) - g y‖ * (L (0, u) / (‖L (0, u)‖ : ℂ))
    have e : L (0, u) = g (y + r * u) - g y := by simp only [L, hp0]
    rw [e, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]
  have hhom' : f'.Homotopic f := by
    refine ⟨⟨⟨H, hH⟩, fun u => rfl, fun u => ?_⟩⟩
    refine Circle.ext ?_
    have h1 := hne 1 u
    rw [hp1] at h1
    have e : L (1, u) = g (x + r * u) - g x := by simp only [L, hp1]
    show L (1, u) / (‖L (1, u)‖ : ℂ) = f u
    rw [e]
    nth_rewrite 1 [hf u]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1))]
  -- the disc of radius `2 r` around `y` lies in `U`
  have hsub : ball y (2 * r) ⊆ U := fun z hz =>
    hball (mem_ball.2 (by linarith [dist_triangle z y x, mem_ball.1 hz]))
  exact isOrientationPreservingAt_of_homotopic_id_circle hr (by linarith) (hc.mono hsub)
    (fun z hz hgz => hz.2 (hi (hsub hz.1) (hsub (mem_ball_self (by linarith))) hgz)) hf'
    (hhom'.trans hhom)

/-- **The local sign is locally constant** for an injective continuous map of an open set of the
plane. -/
theorem eventually_localSign_eq {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : Set.InjOn g U) {x : ℂ} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, localSign g y = localSign g x := by
  by_cases h : IsOrientationPreservingAt g x
  · filter_upwards [eventually_isOrientationPreservingAt hU hc hi hx h] with y hy
    rw [localSign, localSign, if_pos hy, if_pos h]
  · have h' : IsOrientationPreservingAt (fun z => conj (g z)) x :=
      (isOrientationPreservingAt_or_conj hU hc hi hx).resolve_left h
    have hc' : ContinuousOn (fun z => conj (g z)) U := continuous_conj.comp_continuousOn hc
    have hi' : Set.InjOn (fun z => conj (g z)) U := fun a ha b hb hab =>
      hi ha hb ((starRingEnd ℂ).injective hab)
    filter_upwards [eventually_isOrientationPreservingAt hU hc' hi' hx h'] with y hy
    have hy' : ¬ IsOrientationPreservingAt g y := fun hgy =>
      not_isOrientationPreservingAt_conj hgy hy
    rw [localSign, localSign, if_neg hy', if_neg h]

end Complex
