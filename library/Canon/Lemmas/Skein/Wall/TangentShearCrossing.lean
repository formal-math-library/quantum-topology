/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# A topological crossing of the wall in a wall chart

A curve of a surface crosses a wall topologically (`Skein.IsCrossingAtB`) when some continuous
function which cuts out the wall near the point changes its sign along the curve; the curve may
be tangent to the wall.  In a wall chart the wall is the line where the first coordinate
vanishes, and this coordinate is such a function.  This file shows that it changes its sign
along every curve which crosses the wall: a continuous function cutting out the wall has one
sign on each of the two halves of a small disc of the chart, and both signs occur on the curve.

## Main results

* `IsPreconnected.forall_pos_or_forall_neg`: a continuous function without zeros on a
  preconnected set has one sign.
* `Skein.KRel.IsWallChart.eventually_chart_zero_of_isCrossingAtB`: the chart coordinate across
  the wall changes its sign along a curve which crosses the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- A continuous function without zeros on a preconnected set is positive on the set or negative
on the set. -/
theorem _root_.IsPreconnected.forall_pos_or_forall_neg {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, f x ≠ 0) : (∀ x ∈ s, 0 < f x) ∨ ∀ x ∈ s, f x < 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨a, ha, hfa⟩ := h1
  obtain ⟨b, hb, hfb⟩ := h2
  obtain ⟨x, hx, hfx⟩ := hs.intermediate_value ha hb hf ⟨hfa, hfb⟩
  exact h0 x hx hfx

/-- The core of `Skein.KRel.IsWallChart.eventually_chart_zero_of_isCrossingAtB`: the case of a
function which is negative on the curve before the parameter and positive after it. -/
theorem IsWallChart.eventually_chart_zero_of_eventually (hψ : IsWallChart o W e ψ) {γ : ℝ → S}
    {t : ℝ} (hγ : ContinuousAt γ t) (hγe : γ t ∈ e.source) {U : Set S}
    (hU : U ∈ 𝓝 (γ t)) {φ : S → ℝ} (hφ : ContinuousOn φ U) (hWU : W ∩ U = {z ∈ U | φ z = 0})
    (hb : ∀ᶠ τ in 𝓝[<] t, φ (γ τ) < 0) (ha : ∀ᶠ τ in 𝓝[>] t, 0 < φ (γ τ)) :
    ((∀ᶠ τ in 𝓝[<] t, e (γ τ) 0 < 0) ∧ ∀ᶠ τ in 𝓝[>] t, 0 < e (γ τ) 0) ∨
      ((∀ᶠ τ in 𝓝[<] t, 0 < e (γ τ) 0) ∧ ∀ᶠ τ in 𝓝[>] t, e (γ τ) 0 < 0) := by
  set z₀ : EuclideanSpace ℝ (Fin 2) := e (γ t) with hz₀
  have hsymm : Continuous e.symm := hψ.isFibreChart.continuous_symm
  -- a disc of the chart inside `U`
  have hpre : e.symm ⁻¹' U ∈ 𝓝 z₀ := by
    refine hsymm.continuousAt.preimage_mem_nhds ?_
    rw [hz₀, e.left_inv hγe]
    exact hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set Dp : Set S := e.symm '' (Metric.ball z₀ r ∩ {z | 0 < z 0}) with hDp
  set Dm : Set S := e.symm '' (Metric.ball z₀ r ∩ {z | z 0 < 0}) with hDm
  have hlin : IsLinearMap ℝ fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hDpc : IsPreconnected Dp :=
    (((convex_ball z₀ r).inter ((convex_Ioi (0 : ℝ)).is_linear_preimage hlin)).isPreconnected).image
      _ hsymm.continuousOn
  have hDmc : IsPreconnected Dm :=
    (((convex_ball z₀ r).inter ((convex_Iio (0 : ℝ)).is_linear_preimage hlin)).isPreconnected).image
      _ hsymm.continuousOn
  have hDpU : Dp ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hball hz.1
  have hDmU : Dm ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hball hz.1
  have hφ0 : ∀ x ∈ U, x ∈ e.source → e x 0 ≠ 0 → φ x ≠ 0 := by
    intro x hxU hxe hx0 hφx
    have hxW : x ∈ W ∩ U := by
      rw [hWU]
      exact ⟨hxU, hφx⟩
    exact hx0 ((hψ.mem_wall_iff x hxe).1 hxW.1)
  have hDp0 : ∀ x ∈ Dp, φ x ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    refine hφ0 _ (hball hz.1) (hψ.symm_mem_source z) ?_
    rw [hψ.apply_symm]
    exact hz.2.ne'
  have hDm0 : ∀ x ∈ Dm, φ x ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    refine hφ0 _ (hball hz.1) (hψ.symm_mem_source z) ?_
    rw [hψ.apply_symm]
    exact hz.2.ne
  -- the curve stays in the disc
  have hP : ∀ᶠ τ in 𝓝 t, γ τ ∈ e.source ∧ e (γ τ) ∈ Metric.ball z₀ r := by
    have h1 : ∀ᶠ τ in 𝓝 t, γ τ ∈ e.source := hγ.eventually (e.open_source.mem_nhds hγe)
    have h2 : ∀ᶠ τ in 𝓝 t, e (γ τ) ∈ Metric.ball z₀ r :=
      ((e.continuousAt hγe).comp hγ).eventually (Metric.ball_mem_nhds z₀ hr)
    exact h1.and h2
  have hpos : ∀ τ, γ τ ∈ e.source → e (γ τ) ∈ Metric.ball z₀ r → 0 < e (γ τ) 0 → γ τ ∈ Dp :=
    fun τ h1 h2 h3 => ⟨e (γ τ), ⟨h2, h3⟩, e.left_inv h1⟩
  have hneg : ∀ τ, γ τ ∈ e.source → e (γ τ) ∈ Metric.ball z₀ r → e (γ τ) 0 < 0 → γ τ ∈ Dm :=
    fun τ h1 h2 h3 => ⟨e (γ τ), ⟨h2, h3⟩, e.left_inv h1⟩
  have hzero : ∀ τ, γ τ ∈ e.source → e (γ τ) ∈ Metric.ball z₀ r → e (γ τ) 0 = 0 →
      φ (γ τ) = 0 := by
    intro τ h1 h2 h3
    have hU' : γ τ ∈ U := by
      have := hball h2
      rwa [mem_preimage, e.left_inv h1] at this
    have hW' : γ τ ∈ W ∩ U := ⟨(hψ.mem_wall_iff _ h1).2 h3, hU'⟩
    rw [hWU] at hW'
    exact hW'.2
  have hPb : ∀ᶠ τ in 𝓝[<] t, γ τ ∈ e.source ∧ e (γ τ) ∈ Metric.ball z₀ r :=
    hP.filter_mono nhdsWithin_le_nhds
  have hPa : ∀ᶠ τ in 𝓝[>] t, γ τ ∈ e.source ∧ e (γ τ) ∈ Metric.ball z₀ r :=
    hP.filter_mono nhdsWithin_le_nhds
  rcases hDpc.forall_pos_or_forall_neg (hφ.mono hDpU) hDp0 with hp | hp <;>
    rcases hDmc.forall_pos_or_forall_neg (hφ.mono hDmU) hDm0 with hm | hm
  · -- positive on both halves: impossible before the parameter
    obtain ⟨τ, hτ, h1, h2⟩ := (hb.and hPb).exists
    rcases lt_trichotomy (e (γ τ) 0) 0 with h3 | h3 | h3
    · exact absurd (hm _ (hneg τ h1 h2 h3)) (not_lt.2 hτ.le)
    · exact absurd (hzero τ h1 h2 h3) hτ.ne
    · exact absurd (hp _ (hpos τ h1 h2 h3)) (not_lt.2 hτ.le)
  · left
    constructor
    · filter_upwards [hb, hPb] with τ hτ hτP
      rcases lt_trichotomy (e (γ τ) 0) 0 with h3 | h3 | h3
      · exact h3
      · exact absurd (hzero τ hτP.1 hτP.2 h3) hτ.ne
      · exact absurd (hp _ (hpos τ hτP.1 hτP.2 h3)) (not_lt.2 hτ.le)
    · filter_upwards [ha, hPa] with τ hτ hτP
      rcases lt_trichotomy (e (γ τ) 0) 0 with h3 | h3 | h3
      · exact absurd (hm _ (hneg τ hτP.1 hτP.2 h3)) (not_lt.2 hτ.le)
      · exact absurd (hzero τ hτP.1 hτP.2 h3) hτ.ne'
      · exact h3
  · right
    constructor
    · filter_upwards [hb, hPb] with τ hτ hτP
      rcases lt_trichotomy (e (γ τ) 0) 0 with h3 | h3 | h3
      · exact absurd (hm _ (hneg τ hτP.1 hτP.2 h3)) (not_lt.2 hτ.le)
      · exact absurd (hzero τ hτP.1 hτP.2 h3) hτ.ne
      · exact h3
    · filter_upwards [ha, hPa] with τ hτ hτP
      rcases lt_trichotomy (e (γ τ) 0) 0 with h3 | h3 | h3
      · exact h3
      · exact absurd (hzero τ hτP.1 hτP.2 h3) hτ.ne'
      · exact absurd (hp _ (hpos τ hτP.1 hτP.2 h3)) (not_lt.2 hτ.le)
  · -- negative on both halves: impossible after the parameter
    obtain ⟨τ, hτ, h1, h2⟩ := (ha.and hPa).exists
    rcases lt_trichotomy (e (γ τ) 0) 0 with h3 | h3 | h3
    · exact absurd (hm _ (hneg τ h1 h2 h3)) (not_lt.2 hτ.le)
    · exact absurd (hzero τ h1 h2 h3) hτ.ne'
    · exact absurd (hp _ (hpos τ h1 h2 h3)) (not_lt.2 hτ.le)

/-- **A topological crossing of the wall, read in a wall chart.**  If a curve of the surface
crosses the wall at a parameter (`Skein.IsCrossingAtB`: no derivative is involved) at a point
of the domain of a wall chart, then the chart coordinate across the wall changes its sign along
the curve at the parameter. -/
theorem IsWallChart.eventually_chart_zero_of_isCrossingAtB (hψ : IsWallChart o W e ψ)
    {γ : ℝ → S} {t : ℝ} (hγ : ContinuousAt γ t) (hγe : γ t ∈ e.source)
    (h : IsCrossingAtB W γ t) :
    ((∀ᶠ τ in 𝓝[<] t, e (γ τ) 0 < 0) ∧ ∀ᶠ τ in 𝓝[>] t, 0 < e (γ τ) 0) ∨
      ((∀ᶠ τ in 𝓝[<] t, 0 < e (γ τ) 0) ∧ ∀ᶠ τ in 𝓝[>] t, e (γ τ) 0 < 0) := by
  obtain ⟨U, hU, φ, hφ, hWU, ⟨hb, ha⟩ | ⟨hb, ha⟩⟩ := h
  · exact hψ.eventually_chart_zero_of_eventually hγ hγe hU hφ hWU hb ha
  · refine hψ.eventually_chart_zero_of_eventually hγ hγe hU (φ := fun z => -φ z) hφ.neg ?_
      ?_ ?_
    · rw [hWU]
      ext z
      simp
    · filter_upwards [hb] with τ hτ
      linarith
    · filter_upwards [ha] with τ hτ
      linarith

end Skein.KRel
