/-
The parameter argument for the derivative of the width.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.LeftSlope
import Mathlib.Topology.Algebra.Order.Field

/-!
# The derivative of the width by the parameter trick

Let `W a t` be increasing in the parameter `a`, tend to `W 1 t` as `a` decreases to one and grow
at most at a bounded rate in time.  Suppose that whenever, along a parameter moving at the rate
`κ`, all short left difference quotients at a time exceed `r`, there is a critical point with
time derivative `D` and parameter derivative `P` with `r ≤ D - κ P + η`, and that `D ≤ B + η` as
soon as `(a - 1) P` is small.  Then over short intervals `W 1` grows at most at the rate `B`: the
parameter runs from `1 + 2 ε` to `1 + ε`, and nothing is differentiated.

## Main results

* `Riemannian.Width.sub_le_of_parameter_trick`: the bound.
-/

open Filter Set
open scoped Topology

namespace Riemannian.Width

/-- **The parameter trick.**  See the documentation of the file. -/
theorem sub_le_of_parameter_trick {W : ℝ → ℝ → ℝ} {t₀ t₁ B C η θ : ℝ} (ht : t₀ ≤ t₁)
    (hη : 0 < η) (hθ : 0 < θ)
    (hlen : t₁ - t₀ < θ / (2 * (|C - B| + 1)))
    (hmono : ∀ a a' t, 1 ≤ a → a ≤ a' → t ∈ Icc t₀ t₁ → W a t ≤ W a' t)
    (hlip : ∀ a ∈ Icc (1 : ℝ) 2, AntitoneOn (fun t => W a t - C * t) (Icc t₀ t₁))
    (hlim : ∀ t ∈ Icc t₀ t₁, Tendsto (fun a => W a t) (𝓝[>] 1) (𝓝 (W 1 t)))
    (hcrit : ∀ a κ r t, 1 < a → a ≤ 1 + θ → 0 < κ → t ∈ Ioc t₀ t₁ →
      (∀ᶠ h in 𝓝[>] 0, W (a + κ * h) (t - h) + r * h ≤ W a t) →
        ∃ D P, 0 ≤ P ∧ D ≤ C ∧ r ≤ D - κ * P + η ∧ ((a - 1) * P ≤ θ → D ≤ B + η)) :
    W 1 t₁ - W 1 t₀ ≤ (B + 3 * η) * (t₁ - t₀) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  set l := t₁ - t₀ with hl
  have hl0 : 0 < l := sub_pos.2 hlt
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), W (1 + ε) t₁ - W (1 + 2 * ε) t₀ ≤ (B + 3 * η) * l := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_le_nhds (lt_min (half_pos hθ) (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
        nhdsWithin_le_nhds] with ε (hε : 0 < ε) hεs
    have hεθ : ε ≤ θ / 2 := hεs.trans (min_le_left _ _)
    have hε2 : ε ≤ 1 / 2 := hεs.trans (min_le_right _ _)
    set κ := ε / l with hκ
    have hκ0 : 0 < κ := div_pos hε hl0
    set a : ℝ → ℝ := fun t => 1 + 2 * ε - κ * (t - t₀) with ha
    have hal : κ * l = ε := div_mul_cancel₀ _ hl0.ne'
    have ha0 : a t₀ = 1 + 2 * ε := by simp [ha]
    have ha1 : a t₁ = 1 + ε := by
      simp only [ha, ← hl]; linarith
    have hrange : ∀ t ∈ Icc t₀ t₁, 1 + ε ≤ a t ∧ a t ≤ 1 + 2 * ε := fun t htI => by
      have h1 : κ * (t - t₀) ≤ κ * l := mul_le_mul_of_nonneg_left (by linarith [htI.2]) hκ0.le
      have h2 : 0 ≤ κ * (t - t₀) := mul_nonneg hκ0.le (by linarith [htI.1])
      constructor <;> simp only [ha] <;> linarith
    have hanti : AntitoneOn (fun t => W (a t) t - C * t) (Icc t₀ t₁) := by
      intro s hs t htI hst
      have h1 := hlip (a t) ⟨by linarith [(hrange t htI).1], by linarith [(hrange t htI).2]⟩ hs htI hst
      have h2 : W (a t) s ≤ W (a s) s :=
        hmono _ _ _ (by linarith [(hrange t htI).1])
          (by simp only [ha]; linarith [mul_le_mul_of_nonneg_left hst hκ0.le]) hs
      simp only at h1 ⊢
      linarith
    have hfreq : ∀ t ∈ Ioc t₀ t₁, ∃ᶠ s in 𝓝[<] t,
        W (a t) t - W (a s) s ≤ (B + 3 * η) * (t - s) := by
      intro t htI
      by_contra hno
      rw [not_frequently] at hno
      have hI : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self htI
      have hmap : Tendsto (fun h : ℝ => t - h) (𝓝[>] 0) (𝓝[<] t) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (continuous_const.sub continuous_id).tendsto' (0 : ℝ) t (sub_zero t)
            |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        · filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
          exact sub_lt_self t hh
      have hev : ∀ᶠ h in 𝓝[>] 0, W (a t + κ * h) (t - h) + (B + 3 * η) * h ≤ W (a t) t := by
        filter_upwards [hmap.eventually hno] with h hh
        rw [not_le, show a (t - h) = a t + κ * h by simp only [ha]; ring,
          show t - (t - h) = h by ring] at hh
        linarith
      obtain ⟨D, P, hP, hD, hle, hgood⟩ := hcrit (a t) κ _ t (by linarith [(hrange t hI).1])
        (by linarith [(hrange t hI).2]) hκ0 htI hev
      by_cases hsmall : (a t - 1) * P ≤ θ
      · have := hgood hsmall
        linarith [mul_nonneg hκ0.le hP]
      · rw [not_le] at hsmall
        have h1 : (a t - 1) * P ≤ 2 * ε * P :=
          mul_le_mul_of_nonneg_right (by linarith [(hrange t hI).2]) hP
        have h2 : θ < κ * P * (2 * l) :=
          lt_of_lt_of_le (hsmall.trans_le h1) (le_of_eq (by rw [← hal]; ring))
        have h4 : (C - B) * (2 * l) ≤ (|C - B| + 1) * (2 * l) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self (C - B)]) (by linarith)
        have h5 : (|C - B| + 1) * (2 * l) < θ := by
          rw [lt_div_iff₀ (by positivity)] at hlen
          linarith
        nlinarith [mul_pos hη hl0]
    have := sub_le_of_frequently_left_slope_le ht hanti hfreq
    rwa [ha0, ha1] at this
  have h1 : Tendsto (fun ε : ℝ => W (1 + ε) t₁) (𝓝[>] 0) (𝓝 (W 1 t₁)) := by
    refine (hlim t₁ (right_mem_Icc.2 ht)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · exact ((continuous_const.add continuous_id).tendsto' (0 : ℝ) 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa using hε
  have h2 : Tendsto (fun ε : ℝ => W (1 + 2 * ε) t₀) (𝓝[>] 0) (𝓝 (W 1 t₀)) := by
    refine (hlim t₀ (left_mem_Icc.2 ht)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' (0 : ℝ) 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa using hε
  exact le_of_tendsto (h1.sub h2) key

end Riemannian.Width
