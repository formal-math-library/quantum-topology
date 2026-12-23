/-
Changes of parameter between two windows of tangles that agree outside the windows.
-/
import Canon.Lemmas.Tangle.Components
import Canon.Lemmas.Analysis.ReparamGluing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Changes of parameter between two windows

Let `[t₀, t₁]` be a window of parameters of a component of a tangle `T` and `[s₀, s₁]` a window
of a component of a tangle `T'`, with the same end points, and suppose that just outside its
window the first component runs on `T'`, but not on the window of `T'`.  Then the two components
differ, just outside the windows, by a change of parameter that extends to a diffeomorphism `φ`
of the line carrying the first window onto the second.

Near each end of the first window the change of parameter is a germ given by
`MonotoneInterpolation.exists_local_reparam`.  Its derivative at the end has the sign fixed by
the order of the end points, since it takes the parameters outside the first window to parameters
outside the second; the two germs are then joined by
`MonotoneInterpolation.exists_contDiff_deriv_pos_between` or its decreasing counterpart.

## Main results

* `TangleB.exists_germ`, `TangleB.exists_germ_notMem_Icc`: the local change of parameter at an end
  of a window.
* `TangleB.exists_gluing_pos`, `TangleB.exists_gluing_neg`: the change of parameter between two
  windows whose end points correspond in the same order, or in the opposite order.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-- A local change of parameter at an end of a window.  The point of the component `κ` of `T` at
the interior parameter `t₀` is the point of the component `κ'` of `T'` at the interior parameter
`s`, and along a set `J` of parameters the points of the first component near `t₀` lie on `T'`.
Then they are the points `T'.comp κ' (ψ t)` for a function `ψ`, smooth near `t₀`, with `ψ t₀ = s`
and non-zero derivative at `t₀`. -/
theorem exists_germ {T T' : TangleB a c} {κ κ' : Fin a ⊕ Fin c} {t₀ s : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) {J : Set ℝ}
    (hJ : UniqueDiffWithinAt ℝ J t₀)
    (hon : ∀ᶠ t in 𝓝[J] t₀, T.comp κ t ∈ T'.carrier) (h₀ : T.comp κ t₀ = T'.comp κ' s) :
    ∃ ψ : ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) ∧ ψ t₀ = s ∧ deriv ψ t₀ ≠ 0 ∧
      ∀ᶠ t in 𝓝[J] t₀, T'.comp κ' (ψ t) = T.comp κ t := by
  refine MonotoneInterpolation.exists_local_reparam
    (Eventually.of_forall fun t => (T.comp_contDiff κ).contDiffAt)
    (Eventually.of_forall fun t => (T'.comp_contDiff κ').contDiffAt) h₀
    (T.comp_deriv_ne_zero κ (Ioo_subset_Icc_self ht₀))
    (T'.comp_deriv_ne_zero κ' (Ioo_subset_Icc_self hs)) hJ fun U hU => ?_
  have hcont : Tendsto (T.comp κ) (𝓝[J] t₀) (𝓝 (T'.comp κ' s)) := by
    rw [← h₀]
    exact ((T.comp_contDiff κ).continuous.tendsto t₀).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually (T'.eventually_mem_carrier_imp_comp κ' hs hU), hon]
    with t ht htc
  obtain ⟨u, hu, hut⟩ := ht htc
  exact ⟨u, hu.1, hut⟩

/-- If the slopes of a function at a point, along a nontrivial filter of parameters different from
the point, are eventually of the sign of `σ`, then so is its derivative: here the slope at `t`
has the sign of `(ψ t - ψ t₀) * (t - t₀)`. -/
theorem deriv_nonneg_of_eventually {ψ : ℝ → ℝ} {t₀ : ℝ} (hψ : DifferentiableAt ℝ ψ t₀)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] t₀)
    (h : ∀ᶠ t in l, 0 ≤ (ψ t - ψ t₀) * (t - t₀)) : 0 ≤ deriv ψ t₀ := by
  refine ge_of_tendsto (hψ.hasDerivAt.tendsto_slope.mono_left hl) ?_
  filter_upwards [h] with t ht
  rw [slope_def_field]
  rcases eq_or_ne t t₀ with rfl | hne
  · simp
  · have h2 : 0 < (t - t₀) ^ 2 := by positivity
    have h3 : (ψ t - ψ t₀) / (t - t₀) = (ψ t - ψ t₀) * (t - t₀) / (t - t₀) ^ 2 := by
      field_simp
    rw [h3]
    exact div_nonneg ht h2.le

/-- The counterpart of `TangleB.deriv_nonneg_of_eventually` for slopes that are eventually
non-positive. -/
theorem deriv_nonpos_of_eventually {ψ : ℝ → ℝ} {t₀ : ℝ} (hψ : DifferentiableAt ℝ ψ t₀)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] t₀)
    (h : ∀ᶠ t in l, (ψ t - ψ t₀) * (t - t₀) ≤ 0) : deriv ψ t₀ ≤ 0 := by
  have h1 : 0 ≤ deriv (fun t => -ψ t) t₀ := by
    refine deriv_nonneg_of_eventually (ψ := fun t => -ψ t) hψ.neg hl ?_
    filter_upwards [h] with t ht
    linarith
  rw [deriv.fun_neg] at h1
  linarith

/-- The local change of parameter at an end of a window, with the side condition of the windows.
In the situation of `TangleB.exists_germ`, let `J` contain `t₀`, and suppose that the points of
the first component at the parameters of `J` near `t₀` and different from `t₀` lie on `T'` but not
on the window `[s₀, s₁]` of the component `κ'`.  Then the change of parameter `ψ` of
`TangleB.exists_germ` takes these parameters outside `[s₀, s₁]`. -/
theorem exists_germ_notMem_Icc {T T' : TangleB a c} {κ κ' : Fin a ⊕ Fin c} {t₀ s s₀ s₁ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) {J : Set ℝ}
    (hJ : UniqueDiffWithinAt ℝ J t₀) (hJ₀ : t₀ ∈ J)
    (hon : ∀ᶠ t in 𝓝[J \ {t₀}] t₀,
      T.comp κ t ∈ T'.carrier ∧ T.comp κ t ∉ T'.comp κ' '' Icc s₀ s₁)
    (h₀ : T.comp κ t₀ = T'.comp κ' s) :
    ∃ ψ : ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) ∧ ψ t₀ = s ∧ deriv ψ t₀ ≠ 0 ∧
      (∀ᶠ t in 𝓝[J] t₀, T'.comp κ' (ψ t) = T.comp κ t) ∧
      ∀ᶠ t in 𝓝[J \ {t₀}] t₀, ψ t ∉ Icc s₀ s₁ := by
  have hJ' : 𝓝[J] t₀ = pure t₀ ⊔ 𝓝[J \ {t₀}] t₀ := by
    rw [← nhdsWithin_insert, insert_sdiff_singleton, insert_eq_of_mem hJ₀]
  have hon' : ∀ᶠ t in 𝓝[J] t₀, T.comp κ t ∈ T'.carrier := by
    rw [hJ', eventually_sup, eventually_pure]
    refine ⟨?_, hon.mono fun t ht => ht.1⟩
    rw [h₀]
    exact T'.mem_carrier_iff_comp.2 ⟨κ', s, Ioo_subset_Icc_self hs, rfl⟩
  obtain ⟨ψ, hsm, hψ, hd, he⟩ := exists_germ ht₀ hs hJ hon' h₀
  refine ⟨ψ, hsm, hψ, hd, he, ?_⟩
  filter_upwards [hon, he.filter_mono (nhdsWithin_mono _ sdiff_subset)] with t ht hte hmem
  exact ht.2 ⟨ψ t, hmem, hte⟩

/-- **A change of parameter between two windows, same direction.**  The window `[t₀, t₁]` of the
component `κ` of `T` and the window `[s₀, s₁]` of the component `κ'` of `T'` have the same end
points, in the same order; just outside the window the points of `T` lie on `T'`, but not on the
window of `T'`.  Then there is a smooth `φ` with positive derivative carrying `t₀, t₁` to
`s₀, s₁`, such that `T'.comp κ' (φ t) = T.comp κ t` for `t` just outside the window, on both
sides. -/
theorem exists_gluing_pos {T T' : TangleB a c} {κ κ' : Fin a ⊕ Fin c} {t₀ t₁ s₀ s₁ : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ < t₁) (ht₁ : t₁ < 1) (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (hl : ∀ᶠ t in 𝓝[<] t₀, T.comp κ t ∈ T'.carrier ∧ T.comp κ t ∉ T'.comp κ' '' Icc s₀ s₁)
    (hr : ∀ᶠ t in 𝓝[>] t₁, T.comp κ t ∈ T'.carrier ∧ T.comp κ t ∉ T'.comp κ' '' Icc s₀ s₁)
    (h₀ : T.comp κ t₀ = T'.comp κ' s₀) (h₁ : T.comp κ t₁ = T'.comp κ' s₁) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ t₀ = s₀ ∧ φ t₁ = s₁ ∧
      (∀ᶠ t in 𝓝[≤] t₀, T'.comp κ' (φ t) = T.comp κ t) ∧
      ∀ᶠ t in 𝓝[≥] t₁, T'.comp κ' (φ t) = T.comp κ t := by
  obtain ⟨ψ₀, hsm₀, hψ₀, hd₀, he₀, hn₀⟩ := exists_germ_notMem_Icc (J := Iic t₀)
    ⟨ht₀, ht.trans ht₁⟩ ⟨hs₀, hs.trans hs₁⟩ (uniqueDiffWithinAt_Iic t₀) self_mem_Iic
    (by rwa [Iic_sdiff_right]) h₀
  obtain ⟨ψ₁, hsm₁, hψ₁, hd₁, he₁, hn₁⟩ := exists_germ_notMem_Icc (J := Ici t₁)
    ⟨ht₀.trans ht, ht₁⟩ ⟨hs₀.trans hs, hs₁⟩ (uniqueDiffWithinAt_Ici t₁) self_mem_Ici
    (by rwa [Ici_sdiff_left]) h₁
  rw [Iic_sdiff_right] at hn₀
  rw [Ici_sdiff_left] at hn₁
  have hc₀ : ContDiffAt ℝ ∞ ψ₀ t₀ := hsm₀.self_of_nhds
  have hc₁ : ContDiffAt ℝ ∞ ψ₁ t₁ := hsm₁.self_of_nhds
  have hpos₀ : 0 < deriv ψ₀ t₀ := by
    refine lt_of_le_of_ne (deriv_nonneg_of_eventually (l := 𝓝[<] t₀)
      (hc₀.differentiableAt (by simp)) (nhdsWithin_mono _ fun t ht => ne_of_lt ht) ?_) hd₀.symm
    have hlt : ∀ᶠ t in 𝓝[<] t₀, ψ₀ t < s₁ :=
      (hc₀.continuousAt.eventually (Iio_mem_nhds (hψ₀.trans_lt hs))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hn₀, hlt, self_mem_nhdsWithin] with t hnot hlt htlt
    have h1 : ψ₀ t < s₀ := by
      by_contra hge
      exact hnot ⟨not_lt.1 hge, hlt.le⟩
    rw [hψ₀]
    exact (mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 htlt)).le
  have hpos₁ : 0 < deriv ψ₁ t₁ := by
    refine lt_of_le_of_ne (deriv_nonneg_of_eventually (l := 𝓝[>] t₁)
      (hc₁.differentiableAt (by simp)) (nhdsWithin_mono _ fun t ht => ne_of_gt ht) ?_) hd₁.symm
    have hgt : ∀ᶠ t in 𝓝[>] t₁, s₀ < ψ₁ t :=
      (hc₁.continuousAt.eventually (Ioi_mem_nhds (hs.trans_eq hψ₁.symm))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hn₁, hgt, self_mem_nhdsWithin] with t hnot hgt htgt
    have h1 : s₁ < ψ₁ t := by
      by_contra hle
      exact hnot ⟨hgt.le, not_lt.1 hle⟩
    rw [hψ₁]
    exact (mul_pos (sub_pos.2 h1) (sub_pos.2 htgt)).le
  obtain ⟨φ, hφ, hφd, e₀, e₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between ht
    hsm₀ hsm₁ (by rw [hψ₀, hψ₁]; exact hs) hpos₀ hpos₁
  refine ⟨φ, hφ, hφd, e₀.self_of_nhds.trans hψ₀, e₁.self_of_nhds.trans hψ₁, ?_, ?_⟩
  · filter_upwards [he₀, e₀.filter_mono nhdsWithin_le_nhds] with t h1 h2
    rw [h2, h1]
  · filter_upwards [he₁, e₁.filter_mono nhdsWithin_le_nhds] with t h1 h2
    rw [h2, h1]

/-- **A change of parameter between two windows, opposite directions.**  As
`TangleB.exists_gluing_pos`, when the end points of the two windows correspond in the opposite
order: then `φ` has negative derivative and carries `t₀, t₁` to `s₁, s₀`. -/
theorem exists_gluing_neg {T T' : TangleB a c} {κ κ' : Fin a ⊕ Fin c} {t₀ t₁ s₀ s₁ : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ < t₁) (ht₁ : t₁ < 1) (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (hl : ∀ᶠ t in 𝓝[<] t₀, T.comp κ t ∈ T'.carrier ∧ T.comp κ t ∉ T'.comp κ' '' Icc s₀ s₁)
    (hr : ∀ᶠ t in 𝓝[>] t₁, T.comp κ t ∈ T'.carrier ∧ T.comp κ t ∉ T'.comp κ' '' Icc s₀ s₁)
    (h₀ : T.comp κ t₀ = T'.comp κ' s₁) (h₁ : T.comp κ t₁ = T'.comp κ' s₀) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, deriv φ t < 0) ∧ φ t₀ = s₁ ∧ φ t₁ = s₀ ∧
      (∀ᶠ t in 𝓝[≤] t₀, T'.comp κ' (φ t) = T.comp κ t) ∧
      ∀ᶠ t in 𝓝[≥] t₁, T'.comp κ' (φ t) = T.comp κ t := by
  obtain ⟨ψ₀, hsm₀, hψ₀, hd₀, he₀, hn₀⟩ := exists_germ_notMem_Icc (J := Iic t₀)
    ⟨ht₀, ht.trans ht₁⟩ ⟨hs₀.trans hs, hs₁⟩ (uniqueDiffWithinAt_Iic t₀) self_mem_Iic
    (by rwa [Iic_sdiff_right]) h₀
  obtain ⟨ψ₁, hsm₁, hψ₁, hd₁, he₁, hn₁⟩ := exists_germ_notMem_Icc (J := Ici t₁)
    ⟨ht₀.trans ht, ht₁⟩ ⟨hs₀, hs.trans hs₁⟩ (uniqueDiffWithinAt_Ici t₁) self_mem_Ici
    (by rwa [Ici_sdiff_left]) h₁
  rw [Iic_sdiff_right] at hn₀
  rw [Ici_sdiff_left] at hn₁
  have hc₀ : ContDiffAt ℝ ∞ ψ₀ t₀ := hsm₀.self_of_nhds
  have hc₁ : ContDiffAt ℝ ∞ ψ₁ t₁ := hsm₁.self_of_nhds
  have hneg₀ : deriv ψ₀ t₀ < 0 := by
    refine lt_of_le_of_ne (deriv_nonpos_of_eventually (l := 𝓝[<] t₀)
      (hc₀.differentiableAt (by simp)) (nhdsWithin_mono _ fun t ht => ne_of_lt ht) ?_) hd₀
    have hgt : ∀ᶠ t in 𝓝[<] t₀, s₀ < ψ₀ t :=
      (hc₀.continuousAt.eventually (Ioi_mem_nhds (hs.trans_eq hψ₀.symm))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hn₀, hgt, self_mem_nhdsWithin] with t hnot hgt htlt
    have h1 : s₁ < ψ₀ t := by
      by_contra hle
      exact hnot ⟨hgt.le, not_lt.1 hle⟩
    rw [hψ₀]
    exact (mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 htlt)).le
  have hneg₁ : deriv ψ₁ t₁ < 0 := by
    refine lt_of_le_of_ne (deriv_nonpos_of_eventually (l := 𝓝[>] t₁)
      (hc₁.differentiableAt (by simp)) (nhdsWithin_mono _ fun t ht => ne_of_gt ht) ?_) hd₁
    have hlt : ∀ᶠ t in 𝓝[>] t₁, ψ₁ t < s₁ :=
      (hc₁.continuousAt.eventually (Iio_mem_nhds (hψ₁.trans_lt hs))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hn₁, hlt, self_mem_nhdsWithin] with t hnot hlt htgt
    have h1 : ψ₁ t < s₀ := by
      by_contra hge
      exact hnot ⟨not_lt.1 hge, hlt.le⟩
    rw [hψ₁]
    exact (mul_neg_of_neg_of_pos (sub_neg.2 h1) (sub_pos.2 htgt)).le
  obtain ⟨φ, hφ, hφd, e₀, e₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_neg_between ht
    hsm₀ hsm₁ (by rw [hψ₀, hψ₁]; exact hs) hneg₀ hneg₁
  refine ⟨φ, hφ, hφd, e₀.self_of_nhds.trans hψ₀, e₁.self_of_nhds.trans hψ₁, ?_, ?_⟩
  · filter_upwards [he₀, e₀.filter_mono nhdsWithin_le_nhds] with t h1 h2
    rw [h2, h1]
  · filter_upwards [he₁, e₁.filter_mono nhdsWithin_le_nhds] with t h1 h2
    rw [h2, h1]

end TangleB
