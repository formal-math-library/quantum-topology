/-
A curve that crosses another one changes its side.
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Convex

/-!
# The sides at a crossing

Let a function near a point of a surface vanish just on a curve and take both signs near the
point. A curve that crosses the first one there, in the sense of a chart, runs from one sign of
the function to the other.

## Main results

* `Surface.exists_sign_of_isPreconnected`
* `Surface.exists_sides_of_crossing`
-/

open Set Function Filter Topology Metric

namespace Surface

/-- A nowhere zero continuous function on a preconnected set has one sign. -/
theorem exists_sign_of_isPreconnected {X : Type*} [TopologicalSpace X] {T : Set X}
    (hT : IsPreconnected T) {h : X → ℝ} (hc : ContinuousOn h T) (h0 : ∀ x ∈ T, h x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ T, 0 < σ * h x := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun x hx => hx.elim⟩
  rcases lt_or_gt_of_ne (h0 x₀ hx₀) with h1 | h1
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    by_contra hcon
    obtain ⟨y, hy, hy0⟩ := hT.intermediate_value hx₀ hx hc
      (show (0 : ℝ) ∈ Icc (h x₀) (h x) from ⟨h1.le, by linarith [not_lt.1 hcon]⟩)
    exact h0 y hy hy0
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    by_contra hcon
    obtain ⟨y, hy, hy0⟩ := hT.intermediate_value hx hx₀ hc
      (show (0 : ℝ) ∈ Icc (h x) (h x₀) from ⟨by linarith [not_lt.1 hcon], h1.le⟩)
    exact h0 y hy hy0

variable {S : Type*} [TopologicalSpace S]

/-- **The sides at a crossing**: a curve `K` that crosses `X` at a point runs there from one
sign to the other of a function that cuts out `X` and takes both signs near the point. -/
theorem exists_sides_of_crossing {X K : Set S} {θ : ℝ → S} (hθ : Continuous θ)
    (hθK : ∀ t, θ t ∈ K) {w δ : ℝ} (hδ : 0 < δ) (hθi : InjOn θ (Icc (w - δ) (w + δ)))
    {h : S → ℝ} (hh : ∀ᶠ y in 𝓝 (θ w), ContinuousAt h y ∧ (y ∈ X ↔ h y = 0))
    (hpos : ∃ᶠ y in 𝓝 (θ w), 0 < h y) (hneg : ∃ᶠ y in 𝓝 (θ w), h y < 0)
    (hc : ∃ c : OpenPartialHomeomorph S ℂ, θ w ∈ c.source ∧ c (θ w) = 0 ∧
      c '' (X ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (K ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ σ κ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < κ ∧ (∀ t ∈ Ioc w (w + κ), 0 < σ * h (θ t)) ∧
      ∀ t ∈ Ico (w - κ) w, σ * h (θ t) < 0 := by
  obtain ⟨c, hwc, hw0, hcX, hcK⟩ := hc
  rw [MarkedSurface.image_inter_source_eq_iff] at hcX hcK
  have h0t : (0 : ℂ) ∈ c.target := hw0 ▸ c.map_source hwc
  have hcw : c.symm 0 = θ w := by rw [← hw0, c.left_inv hwc]
  have hnhd : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ c.target ∧ ContinuousAt h (c.symm y) ∧
      (c.symm y ∈ X ↔ h (c.symm y) = 0) :=
    (show ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ c.target from c.open_target.mem_nhds h0t).and
      ((hcw ▸ (c.continuousAt_symm h0t).tendsto : Tendsto c.symm (𝓝 0) (𝓝 (θ w))).eventually hh)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnhd
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ y ∈ ball (0 : ℂ) r ∩ {z | 0 < s * z.im}, 0 < σ * h (c.symm y) := by
    intro s hs
    have hconv : Convex ℝ (ball (0 : ℂ) r ∩ {z | 0 < s * z.im}) := by
      refine (convex_ball _ _).inter ?_
      rcases hs with rfl | rfl
      · simpa using convex_halfSpace_im_gt (0 : ℝ)
      · simpa using convex_halfSpace_im_lt (0 : ℝ)
    refine exists_sign_of_isPreconnected hconv.isPreconnected
      (fun y hy => ((hball y hy.1).2.1.comp
        (c.continuousAt_symm (hball y hy.1).1)).continuousWithinAt) ?_
    rintro y ⟨hy, hy'⟩ h0
    obtain ⟨h1, -, h3⟩ := hball y hy
    have hX := (hcX _ (c.map_target h1)).1 (h3.2 h0)
    rw [c.right_inv h1] at hX
    simp [show y.im = 0 from hX] at hy'
  obtain ⟨σp, hσp, hp⟩ := hside 1 (Or.inl rfl)
  obtain ⟨σm, hσm, hm⟩ := hside (-1) (Or.inr rfl)
  -- the two halves go to the two sides
  have hopp : σm = -σp := by
    by_contra hne
    have heq : σm = σp := by
      rcases hσp with rfl | rfl <;> rcases hσm with rfl | rfl <;> simp_all
    rw [heq] at hm
    have hev : ∀ᶠ y in 𝓝 (θ w), 0 ≤ σp * h y := by
      filter_upwards [c.open_source.mem_nhds hwc, (c.continuousAt hwc).preimage_mem_nhds
        (show ball (0 : ℂ) r ∈ 𝓝 (c (θ w)) by rw [hw0]; exact ball_mem_nhds _ hr)] with y hy hyr
      rcases lt_trichotomy (c y).im 0 with hi | hi | hi
      · have := hm _ ⟨hyr, show 0 < (-1 : ℝ) * (c y).im by linarith⟩
        rw [c.left_inv hy] at this
        exact this.le
      · have := (hball _ hyr).2.2
        rw [c.left_inv hy] at this
        simp [this.1 ((hcX y hy).2 hi)]
      · have := hp _ ⟨hyr, show 0 < (1 : ℝ) * (c y).im by linarith⟩
        rw [c.left_inv hy] at this
        exact this.le
    rcases hσp with rfl | rfl
    · obtain ⟨y, h1, h2⟩ := (hneg.and_eventually hev).exists
      linarith
    · obtain ⟨y, h1, h2⟩ := (hpos.and_eventually hev).exists
      linarith
  -- along the curve the coordinate of the chart is monotone
  obtain ⟨κ₀, hκ₀, hκ⟩ := Metric.eventually_nhds_iff.1
    ((hθ.continuousAt.eventually (c.open_source.mem_nhds hwc)).and
      (((c.continuousAt hwc).comp hθ.continuousAt).eventually
        (show ∀ᶠ y in 𝓝 (c (θ w)), y ∈ ball (0 : ℂ) r from hw0.symm ▸ ball_mem_nhds _ hr)))
  set κ := min (κ₀ / 2) δ
  have hκp : 0 < κ := lt_min (half_pos hκ₀) hδ
  have hκ' : κ ≤ κ₀ / 2 ∧ κ ≤ δ := ⟨min_le_left _ _, min_le_right _ _⟩
  have hI : ∀ t ∈ Icc (w - κ) (w + κ), θ t ∈ c.source ∧ c (θ t) ∈ ball (0 : ℂ) r := fun t ht =>
    hκ (show dist t w < κ₀ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hκ'.1])
  set v : ℝ → ℝ := fun t => (c (θ t)).im
  have hre : ∀ t ∈ Icc (w - κ) (w + κ), (c (θ t)).re = 0 := fun t ht =>
    (hcK _ (hI t ht).1).1 (hθK t)
  have hvc : ContinuousOn v (Icc (w - κ) (w + κ)) := Complex.continuous_im.comp_continuousOn
    (c.continuousOn.comp hθ.continuousOn fun t ht => (hI t ht).1)
  have hvi : InjOn v (Icc (w - κ) (w + κ)) := fun s hs t ht e =>
    hθi ⟨by linarith [hs.1, hκ'.2], by linarith [hs.2, hκ'.2]⟩
      ⟨by linarith [ht.1, hκ'.2], by linarith [ht.2, hκ'.2]⟩
      (c.injOn (hI s hs).1 (hI t ht).1 (Complex.ext ((hre s hs).trans (hre t ht).symm) e))
  have hwI : w ∈ Icc (w - κ) (w + κ) := ⟨by linarith, by linarith⟩
  have hv0 : v w = 0 := by simp [v, hw0]
  have hrule : ∀ t ∈ Icc (w - κ) (w + κ),
      (0 < v t → 0 < σp * h (θ t)) ∧ (v t < 0 → σp * h (θ t) < 0) := by
    intro t ht
    constructor <;> intro hv
    · have := hp _ ⟨(hI t ht).2, show 0 < (1 : ℝ) * v t by linarith⟩
      rwa [c.left_inv (hI t ht).1] at this
    · have := hm _ ⟨(hI t ht).2, show 0 < (-1 : ℝ) * v t by linarith⟩
      rw [c.left_inv (hI t ht).1, hopp] at this
      linarith
  rcases hvc.strictMonoOn_of_injOn_Icc' (by linarith) hvi with hv | hv
  · refine ⟨σp, κ, hσp, hκp, fun t ht => (hrule t ⟨by linarith [ht.1], ht.2⟩).1 ?_,
      fun t ht => (hrule t ⟨ht.1, by linarith [ht.2]⟩).2 ?_⟩
    · exact hv0 ▸ hv hwI ⟨by linarith [ht.1], ht.2⟩ ht.1
    · exact hv0 ▸ hv ⟨ht.1, by linarith [ht.2]⟩ hwI ht.2
  · refine ⟨-σp, κ, by rcases hσp with rfl | rfl <;> simp, hκp, fun t ht => ?_, fun t ht => ?_⟩
    · have h' : v t < 0 := hv0 ▸ hv hwI ⟨by linarith [ht.1], ht.2⟩ ht.1
      linarith [(hrule t ⟨by linarith [ht.1], ht.2⟩).2 h']
    · have h' : 0 < v t := hv0 ▸ hv ⟨ht.1, by linarith [ht.2]⟩ hwI ht.2
      linarith [(hrule t ⟨ht.1, by linarith [ht.2]⟩).1 h']

end Surface
