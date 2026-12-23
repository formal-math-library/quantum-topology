/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.EndFrame

/-!
# Windows at the ends of arcs on which a coordinate of the shadow is monotone

At an end of an arc of a germ of a tangle the velocity of the shadow does not vanish, and its
first coordinate in the preferred chart at the end point is not negative.  So on a short window
some coordinate of the shadow in this chart has nonvanishing derivative.

## Main results

* `Skein.KRel.IsTangleGerm.endVelocity_zero_nonneg`: the velocity does not point outwards.
* `Skein.KRel.IsTangleGerm.exists_coord_window`: the window of a coordinate with nonzero
  derivative at the end.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- A function with nonvanishing derivative on a segment is injective there. -/
theorem injOn_Icc_of_hasDerivWithinAt_ne_zero {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) (hne : ∀ x ∈ Icc a b, f' x ≠ 0) :
    InjOn f (Icc a b) := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x ≠ f y := by
    intro x hx y hy hxy hfxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hxy
      (fun t ht => (hd t (hsub ht)).continuousWithinAt.mono hsub) hfxy fun t ht =>
      (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt ht.1) (ht.2.trans_le hy.2))
    exact hne z (hsub (Ioo_subset_Icc_self hz)) hz0
  intro x hx y hy hfxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hfxy (key x hx y hy h)
  · exact h
  · exact absurd hfxy.symm (key y hy x hx h)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The coordinates of the shadow of an arc in the preferred chart at its end point. -/
def endCoord (a : Fin m → ℝ × ℝ → S × ℝ) (j : Fin m) (b : Bool) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  extChartAt (𝓡∂ 2) (endShadow a j b 0) (endShadow a j b τ)

/-- The velocity at an end does not point out of the surface. -/
theorem IsTangleGerm.endVelocity_zero_nonneg (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m)
    (b : Bool) : 0 ≤ endVelocity a j b 0 := by
  obtain ⟨w, hw, hw4, -, hsm, h0, hpos⟩ := hg.endShadow_chart j b
  have hd : DifferentiableWithinAt ℝ (endCoord a j b) (Icc 0 w) 0 :=
    hsm.differentiableOn (by simp) 0 ⟨le_rfl, hw.le⟩
  rw [endVelocity_eq_derivWithin hw (by linarith)
    ((hg.contMDiffOn_endShadow j b 0 ⟨le_rfl, zero_le_one⟩).mdifferentiableWithinAt (by simp))]
  have hc : HasDerivWithinAt (fun τ => endCoord a j b τ 0)
      (derivWithin (endCoord a j b) (Icc 0 w) 0 0) (Ioc 0 w) 0 :=
    (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      ).comp_hasDerivWithinAt (0 : ℝ) hd.hasDerivWithinAt).mono Ioc_subset_Icc_self
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp)] at hc
  have : (𝓝[Ioc (0 : ℝ) w] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hw.ne]
    exact ⟨le_rfl, hw.le⟩
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [slope_def_field]
  refine div_nonneg ?_ (by linarith [hτ.1])
  have := hpos τ hτ
  simp only [endCoord]
  linarith [h0]

/-- **A window with a monotone coordinate.**  A coordinate of the velocity at an end which is not
zero stays away from zero on a short window of the shadow in the preferred chart at the end
point. -/
theorem IsTangleGerm.exists_coord_window (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m) (b : Bool)
    {i : Fin 2} (hi : endVelocity a j b i ≠ 0) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ w : ℝ, 0 < w ∧ w ≤ w₀ ∧ w ≤ 1 / 4 ∧
      (∀ τ ∈ Icc (0 : ℝ) w,
        endShadow a j b τ ∈ (extChartAt (𝓡∂ 2) (endShadow a j b 0)).source) ∧
      ContDiffOn ℝ ∞ (endCoord a j b) (Icc 0 w) ∧
      (∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ endCoord a j b τ 0 ∧ (endCoord a j b τ 0 = 0 ↔ τ = 0)) ∧
      derivWithin (endCoord a j b) (Icc 0 w) 0 = endVelocity a j b ∧
      ∀ τ ∈ Icc (0 : ℝ) w, derivWithin (endCoord a j b) (Icc 0 w) τ i ≠ 0 := by
  obtain ⟨w₁, hw₁, hw14, hsrc, hsm, h0, hpos⟩ := hg.endShadow_chart j b
  have hv := endVelocity_eq_derivWithin (a := a) (j := j) (b := b) hw₁ (by linarith)
    ((hg.contMDiffOn_endShadow j b 0 ⟨le_rfl, zero_le_one⟩).mdifferentiableWithinAt (by simp))
  have hcont : ContinuousOn (fun τ => derivWithin (endCoord a j b) (Icc 0 w₁) τ i) (Icc 0 w₁) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hsm.continuousOn_derivWithin (uniqueDiffOn_Icc hw₁) (by simp))
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) w₁] 0, derivWithin (endCoord a j b) (Icc 0 w₁) τ i ≠ 0 :=
    (hcont 0 ⟨le_rfl, hw₁.le⟩).eventually (isOpen_ne.mem_nhds (by
      show derivWithin (endCoord a j b) (Icc 0 w₁) 0 i ≠ 0
      unfold endCoord
      rwa [← hv]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨w, hw, hwε, hww₁, hww₀⟩ : ∃ w : ℝ, 0 < w ∧ w < ε ∧ w ≤ w₁ ∧ w ≤ w₀ :=
    ⟨min (ε / 2) (min w₁ w₀), lt_min (half_pos hε) (lt_min hw₁ hw₀),
      (min_le_left _ _).trans_lt (half_lt_self hε), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsub : Icc (0 : ℝ) w ⊆ Icc 0 w₁ := Icc_subset_Icc le_rfl hww₁
  have hder : ∀ τ ∈ Icc (0 : ℝ) w, derivWithin (endCoord a j b) (Icc 0 w) τ =
      derivWithin (endCoord a j b) (Icc 0 w₁) τ := fun τ hτ =>
    derivWithin_subset hsub (uniqueDiffOn_Icc hw τ hτ) (hsm.differentiableOn (by simp) τ (hsub hτ))
  refine ⟨w, hw, hww₀, hww₁.trans hw14, fun τ hτ => hsrc τ (hsub hτ), hsm.mono hsub,
    fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
  · rcases hτ.1.eq_or_lt with rfl | hτ0
    · exact ⟨h0.ge, iff_of_true h0 rfl⟩
    · have hp := hpos τ ⟨hτ0, hτ.2.trans hww₁⟩
      exact ⟨hp.le, iff_of_false hp.ne' hτ0.ne'⟩
  · rw [hder 0 ⟨le_rfl, hw.le⟩, hv]
    rfl
  · rw [hder τ hτ]
    exact hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact hτ.2.trans_lt hwε) (hsub hτ)

end Skein.KRel
