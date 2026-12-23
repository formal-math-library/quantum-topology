/-
A hypersurface is not a slice of codimension two of a chart.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# A hypersurface is not a slice of codimension two

The zero set of a continuous function that changes sign near a point `x` separates every
neighbourhood of `x`.  The part of a ball of the half-space `{w | 0 ≤ w₀}` of `ℝ⁴` off the plane
`w₂ = w₃ = 0` is connected.  So no chart around `x` with values in the half-space carries the zero
set onto that plane: a hypersurface is not a surface.

## Main results

* `Manifold.not_exists_chart_slice_of_frequently`: the zero set of a continuous function that
  takes positive and negative values arbitrarily near `x` is not the slice `w₂ = w₃ = 0` of a
  chart around `x` with values in the half-space of `ℝ⁴`.
* `Manifold.not_exists_chart_slice_hyperplane`: the hyperplane `z₃ = 0` of the half-space of `ℝ⁴`
  is not such a slice near the origin.
-/

open Set Topology Filter

noncomputable section

namespace Manifold

/-- **The zero set of a function that changes sign is not a slice of codimension two.**  Let `g`
be a continuous function on a space `W` that vanishes at `x` and takes positive and negative
values in every neighbourhood of `x`.  Then no homeomorphism `φ` of an open neighbourhood of `x`
onto an open subset of the half-space of `ℝ⁴` carries the zero set of `g` onto the plane where
the coordinates `2` and `3` vanish. -/
theorem not_exists_chart_slice_of_frequently {W : Type*} [TopologicalSpace W] {g : W → ℝ}
    (hg : Continuous g) {x : W} (hx : g x = 0) (hpos : ∃ᶠ y in 𝓝 x, 0 < g y)
    (hneg : ∃ᶠ y in 𝓝 x, g y < 0) :
    ¬ ∃ φ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1)), x ∈ φ.source ∧
      ∀ y ∈ φ.source, g y = 0 ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0 := by
  rintro ⟨φ, hxφ, hφ⟩
  obtain ⟨hp2, hp3⟩ := (hφ x hxφ).1 hx
  -- a ball around `φ x` whose points in the half-space lie in the range of `φ`
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 φ.open_target
  have hpO : (φ x).1 ∈ O := by
    have h1 : φ x ∈ Subtype.val ⁻¹' O := hOt ▸ φ.map_source hxφ
    exact h1
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hpO
  have hball : ∀ w : EuclideanHalfSpace (3 + 1), w.1 ∈ Metric.ball (φ x).1 r → w ∈ φ.target :=
    fun w hw => hOt ▸ (show w ∈ Subtype.val ⁻¹' O from hrO hw)
  -- the function `g` read in the chart does not vanish on the ball off the plane
  have hGne : ∀ w : EuclideanHalfSpace (3 + 1), w.1 ∈ Metric.ball (φ x).1 r →
      ¬ (w.1 2 = 0 ∧ w.1 3 = 0) → g (φ.symm w) ≠ 0 := by
    intro w hw hwL h0
    have h1 := (hφ _ (φ.map_target (hball w hw))).1 h0
    rw [φ.right_inv (hball w hw)] at h1
    exact hwL h1
  -- along a segment of the ball off the plane the sign does not change
  have hseg : ∀ a b : EuclideanHalfSpace (3 + 1), a.1 ∈ Metric.ball (φ x).1 r →
      b.1 ∈ Metric.ball (φ x).1 r →
      (∀ t ∈ Icc (0 : ℝ) 1, ¬ ((1 - t) * a.1 2 + t * b.1 2 = 0 ∧
        (1 - t) * a.1 3 + t * b.1 3 = 0)) →
      0 < g (φ.symm a) * g (φ.symm b) := by
    intro a b ha hb hab
    have hnn : ∀ t : Icc (0 : ℝ) 1, 0 ≤ ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) 0 := by
      intro t
      have h1 : 0 ≤ (1 - (t : ℝ)) * a.1 0 := mul_nonneg (sub_nonneg.2 t.2.2) a.2
      have h2 : 0 ≤ (t : ℝ) * b.1 0 := mul_nonneg t.2.1 b.2
      simpa using add_nonneg h1 h2
    set γ : Icc (0 : ℝ) 1 → EuclideanHalfSpace (3 + 1) :=
      fun t => ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1, hnn t⟩ with hγ
    have hγc : Continuous γ := Continuous.subtype_mk (by fun_prop) _
    have hγball : ∀ t, (γ t).1 ∈ Metric.ball (φ x).1 r := fun t =>
      convex_ball (φ x).1 r ha hb (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    have hγL : ∀ t, ¬ ((γ t).1 2 = 0 ∧ (γ t).1 3 = 0) := by
      intro t
      have h1 := hab t t.2
      simpa [hγ] using h1
    have hc : Continuous fun t => g (φ.symm (γ t)) :=
      hg.comp (φ.continuousOn_symm.comp_continuous hγc fun t => hball _ (hγball t))
    have h0 : γ ⟨0, by simp⟩ = a := Subtype.ext (by simp [hγ])
    have h1 : γ ⟨1, by simp⟩ = b := Subtype.ext (by simp [hγ])
    have hane : g (φ.symm a) ≠ 0 := h0 ▸ hGne _ (hγball _) (hγL _)
    have hbne : g (φ.symm b) ≠ 0 := h1 ▸ hGne _ (hγball _) (hγL _)
    by_contra hcon
    have hzero : ∃ t, g (φ.symm (γ t)) = 0 := by
      rcases lt_or_gt_of_ne hane with ha0 | ha0
      · have hb0 : 0 < g (φ.symm b) := by
          by_contra hb0
          exact hcon (mul_pos_of_neg_of_neg ha0 (lt_of_le_of_ne (not_lt.1 hb0) hbne))
        exact intermediate_value_univ (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ⟨1, by simp⟩ hc
          ⟨by rw [h0]; exact ha0.le, by rw [h1]; exact hb0.le⟩
      · have hb0 : g (φ.symm b) < 0 := by
          by_contra hb0
          exact hcon (mul_pos ha0 (lt_of_le_of_ne (not_lt.1 hb0) hbne.symm))
        exact intermediate_value_univ (⟨1, by simp⟩ : Icc (0 : ℝ) 1) ⟨0, by simp⟩ hc
          ⟨by rw [h1]; exact hb0.le, by rw [h0]; exact ha0.le⟩
    obtain ⟨t, ht⟩ := hzero
    exact hGne _ (hγball t) (hγL t) ht
  -- two base points of the ball, off the plane in the directions of the coordinates `2` and `3`
  have hr2 : 0 < r / 2 := half_pos hr
  have hm : ∀ i : Fin (3 + 1), i ≠ 0 →
      0 ≤ ((φ x).1 + (r / 2) • EuclideanSpace.single i (1 : ℝ)) 0 := by
    intro i hi
    simpa [hi.symm] using (φ x).2
  set m₁ : EuclideanHalfSpace (3 + 1) :=
    ⟨(φ x).1 + (r / 2) • EuclideanSpace.single 2 (1 : ℝ), hm 2 (by decide)⟩ with hm₁
  set m₂ : EuclideanHalfSpace (3 + 1) :=
    ⟨(φ x).1 + (r / 2) • EuclideanSpace.single 3 (1 : ℝ), hm 3 (by decide)⟩ with hm₂
  have hmball : ∀ i : Fin (3 + 1),
      (φ x).1 + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball (φ x).1 r := by
    intro i
    have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (3 + 1)))‖ = 1 := by
      simp
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr2, h1]
    linarith
  have hm₁2 : m₁.1 2 = r / 2 := by simp [hm₁, hp2]
  have hm₁3 : m₁.1 3 = 0 := by simp [hm₁, hp3]
  have hm₂2 : m₂.1 2 = 0 := by simp [hm₂, hp2]
  have hm₂3 : m₂.1 3 = r / 2 := by simp [hm₂, hp3]
  have h21 : 0 < g (φ.symm m₂) * g (φ.symm m₁) := by
    refine hseg m₂ m₁ (hmball 3) (hmball 2) fun t _ => ?_
    rw [hm₁2, hm₁3, hm₂2, hm₂3]
    rintro ⟨h1, h2⟩
    have ht0 : t = 0 := by
      have h3 : t * (r / 2) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · linarith
    rw [ht0] at h2
    linarith
  -- every point of the ball off the plane has the sign of the first base point
  have hsame : ∀ a : EuclideanHalfSpace (3 + 1), a.1 ∈ Metric.ball (φ x).1 r →
      ¬ (a.1 2 = 0 ∧ a.1 3 = 0) → 0 < g (φ.symm a) * g (φ.symm m₁) := by
    intro a ha haL
    by_cases hcase : a.1 3 ≠ 0 ∨ 0 < a.1 2
    · refine hseg a m₁ ha (hmball 2) fun t ht => ?_
      rw [hm₁2, hm₁3]
      rintro ⟨h1, h2⟩
      rcases hcase with h3 | h3
      · have ht1 : 1 - t = 0 := by
          rcases mul_eq_zero.1 (by linarith : (1 - t) * a.1 3 = 0) with h | h
          · exact h
          · exact absurd h h3
        rw [ht1] at h1
        have ht : t = 1 := by linarith
        rw [ht] at h1
        linarith
      · have h4 : 0 ≤ (1 - t) * a.1 2 := mul_nonneg (sub_nonneg.2 ht.2) h3.le
        have h5 : 0 ≤ t * (r / 2) := mul_nonneg ht.1 hr2.le
        have h6 : (1 - t) * a.1 2 = 0 := by linarith
        have h7 : t * (r / 2) = 0 := by linarith
        have ht0 : t = 0 := by
          rcases mul_eq_zero.1 h7 with h | h
          · exact h
          · linarith
        rw [ht0] at h6
        linarith
    · rw [not_or, not_not, not_lt] at hcase
      obtain ⟨h3, h2⟩ := hcase
      have h2' : a.1 2 ≠ 0 := fun h => haL ⟨h, h3⟩
      have ha2 : 0 < g (φ.symm a) * g (φ.symm m₂) := by
        refine hseg a m₂ ha (hmball 3) fun t _ => ?_
        rw [hm₂2, hm₂3, h3]
        rintro ⟨h4, h5⟩
        have ht0 : t = 0 := by
          rcases mul_eq_zero.1 (by linarith : t * (r / 2) = 0) with h | h
          · exact h
          · linarith
        rw [ht0] at h4
        exact h2' (by linarith)
      by_contra hcon
      have h8 : 0 < (g (φ.symm a) * g (φ.symm m₂)) * (g (φ.symm m₂) * g (φ.symm m₁)) :=
        mul_pos ha2 h21
      nlinarith [sq_nonneg (g (φ.symm m₂)), not_lt.1 hcon]
  -- points of both signs in the ball
  have hU : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ (φ y).1 ∈ Metric.ball (φ x).1 r := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ φ.source := φ.open_source.mem_nhds hxφ
    have h2 : ∀ᶠ y in 𝓝 x, φ y ∈ Subtype.val ⁻¹' Metric.ball (φ x).1 r :=
      (φ.continuousAt hxφ).preimage_mem_nhds
        ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hr))
    exact h1.and h2
  obtain ⟨y₁, hy₁, hy₁s, hy₁b⟩ := (hpos.and_eventually hU).exists
  obtain ⟨y₂, hy₂, hy₂s, hy₂b⟩ := (hneg.and_eventually hU).exists
  have hL : ∀ y ∈ φ.source, g y ≠ 0 → ¬ ((φ y).1 2 = 0 ∧ (φ y).1 3 = 0) :=
    fun y hy hgy h => hgy ((hφ y hy).2 h)
  have h1 := hsame (φ y₁) hy₁b (hL y₁ hy₁s hy₁.ne')
  have h2 := hsame (φ y₂) hy₂b (hL y₂ hy₂s hy₂.ne)
  rw [φ.left_inv hy₁s] at h1
  rw [φ.left_inv hy₂s] at h2
  have h3 : 0 < g (φ.symm m₁) := (mul_pos_iff_of_pos_left hy₁).1 h1
  linarith [mul_neg_of_neg_of_pos hy₂ h3]

/-- The points `ε e₃` of the half-space of `ℝ⁴` tend to the origin as `ε` tends to `0`. -/
theorem tendsto_smul_single_three :
    Tendsto (fun ε : ℝ => (⟨ε • EuclideanSpace.single 3 (1 : ℝ), by simp⟩ :
      EuclideanHalfSpace (3 + 1))) (𝓝 0) (𝓝 ⟨0, le_rfl⟩) := by
  have hf : Continuous fun ε : ℝ => (⟨ε • EuclideanSpace.single 3 (1 : ℝ), by simp⟩ :
      EuclideanHalfSpace (3 + 1)) := Continuous.subtype_mk (by fun_prop) _
  have h0 : (⟨(0 : ℝ) • EuclideanSpace.single 3 (1 : ℝ), by simp⟩ :
      EuclideanHalfSpace (3 + 1)) = ⟨0, le_rfl⟩ := Subtype.ext (zero_smul _ _)
  have h := hf.tendsto 0
  rwa [h0] at h

/-- **A hyperplane is not a slice of codimension two.**  No homeomorphism of an open
neighbourhood of the origin of the half-space of `ℝ⁴` onto an open subset of the half-space
carries the hyperplane `z₃ = 0` onto the plane where the coordinates `2` and `3` vanish. -/
theorem not_exists_chart_slice_hyperplane :
    ¬ ∃ φ : OpenPartialHomeomorph (EuclideanHalfSpace (3 + 1)) (EuclideanHalfSpace (3 + 1)),
      (⟨0, le_rfl⟩ : EuclideanHalfSpace (3 + 1)) ∈ φ.source ∧
        ∀ y ∈ φ.source, y ∈ {z : EuclideanHalfSpace (3 + 1) | z.1 3 = 0} ↔
          (φ y).1 2 = 0 ∧ (φ y).1 3 = 0 := by
  refine not_exists_chart_slice_of_frequently
    (g := fun z : EuclideanHalfSpace (3 + 1) => z.1 3) ?_ rfl ?_ ?_
  · exact (EuclideanSpace.proj (3 : Fin (3 + 1)) :
      EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  · refine tendsto_smul_single_three.frequently ?_
    simpa using frequently_gt_nhds (0 : ℝ)
  · refine tendsto_smul_single_three.frequently ?_
    simpa using frequently_lt_nhds (0 : ℝ)

end Manifold
