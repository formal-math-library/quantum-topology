/-
A loop in the plane that passes through its base point half way.
-/
import Canon.Lemmas.Manifold3.PlaneGraph

/-!
# A figure eight at a vertex of the dumbbell graph

The closed path `s ↦ -1 + (-s ^ 2 (1 - s ^ 2), s (1 - s ^ 2))` for `s = 2 t - 1` runs once round
a lobe below the real axis and once round a lobe above it.  It is injective on the open interval
but returns to its base point `-1` half way, so its image is no loop: removing the base point
disconnects it.  In the dumbbell graph it replaces the left loop.

## Main definitions

* `Manifold3.PlaneGraph.figureEight`: the path.
* `Manifold3.PlaneGraph.eightEdge`: the edges of the dumbbell graph with a figure eight as the
  left loop.
-/

open Set

namespace Manifold3.PlaneGraph

/-- The figure eight at `-1`. -/
def figureEight : C(unitInterval, ℂ) :=
  ⟨fun t => ⟨-1 - (2 * (t : ℝ) - 1) ^ 2 * (1 - (2 * (t : ℝ) - 1) ^ 2),
    (2 * (t : ℝ) - 1) * (1 - (2 * (t : ℝ) - 1) ^ 2)⟩, continuous_mk (by fun_prop) (by fun_prop)⟩

theorem figureEight_re (t : unitInterval) :
    (figureEight t).re = -1 - (2 * (t : ℝ) - 1) ^ 2 * (1 - (2 * (t : ℝ) - 1) ^ 2) := rfl

theorem figureEight_im (t : unitInterval) :
    (figureEight t).im = (2 * (t : ℝ) - 1) * (1 - (2 * (t : ℝ) - 1) ^ 2) := rfl

theorem figureEight_zero : figureEight 0 = -1 := by
  apply Complex.ext
  · rw [figureEight_re]; simp
  · rw [figureEight_im]; simp

theorem figureEight_one : figureEight 1 = -1 := by
  apply Complex.ext
  · rw [figureEight_re]; simp; norm_num
  · rw [figureEight_im]; simp; norm_num

/-- The figure eight lies in the half plane to the left of its base point. -/
theorem figureEight_re_le (t : unitInterval) : (figureEight t).re ≤ -1 := by
  rw [figureEight_re]
  nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2), sq_nonneg (2 * (t : ℝ) - 1)]

/-- The figure eight meets the vertical line through its base point, and the real axis, in its
base point only. -/
theorem figureEight_eq_base {t : unitInterval}
    (h : (figureEight t).re = -1 ∨ (figureEight t).im = 0) : figureEight t = -1 := by
  have key : (2 * (t : ℝ) - 1) * (1 - (2 * (t : ℝ) - 1) ^ 2) = 0 := by
    rcases h with h | h
    · rw [figureEight_re] at h
      have h2 : (2 * (t : ℝ) - 1) ^ 2 * (1 - (2 * (t : ℝ) - 1) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rw [pow_eq_zero_iff two_ne_zero] at h3
        rw [h3, zero_mul]
      · rw [h3, mul_zero]
    · rwa [figureEight_im] at h
  apply Complex.ext
  · rw [figureEight_re, Complex.neg_re, Complex.one_re]
    linear_combination (-(2 * (t : ℝ) - 1)) * key
  · rw [figureEight_im, key]
    simp

/-- The figure eight is injective on the open interval. -/
theorem figureEight_inj {s t : unitInterval} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (ht0 : t ≠ 0)
    (ht1 : t ≠ 1) (h : figureEight s = figureEight t) : s = t := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [figureEight_re, figureEight_re] at hre
  rw [figureEight_im, figureEight_im] at him
  have pos : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → (1 : ℝ) - (2 * (u : ℝ) - 1) ^ 2 ≠ 0 := by
    intro u h0 h1 hu
    have h2 : (u : ℝ) * (1 - u) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h0 (Subtype.ext h3)
    · exact h1 (Subtype.ext (show (u : ℝ) = 1 by linarith))
  have h2 : ((2 * (s : ℝ) - 1) - (2 * (t : ℝ) - 1)) *
      ((2 * (s : ℝ) - 1) * (1 - (2 * (s : ℝ) - 1) ^ 2)) = 0 := by
    linear_combination -1 * hre - (2 * (t : ℝ) - 1) * him
  apply Subtype.ext
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · have hs : (2 * (s : ℝ) - 1) = 0 := (mul_eq_zero.mp h3).resolve_right (pos s hs0 hs1)
    rw [hs, zero_mul] at him
    have ht : (2 * (t : ℝ) - 1) = 0 := (mul_eq_zero.mp him.symm).resolve_right (pos t ht0 ht1)
    linarith

/-- The edges of the dumbbell graph with a figure eight as the left loop. -/
def eightEdge : Fin 3 → Set ℂ :=
  ![range figureEight, range (teardrop 1 1), range (arc 0)]

/-- The figure eight is not the image of a closed path at its base point that is injective away
from its ends. -/
theorem not_injective_of_range_eq_figureEight (c : C(unitInterval, ℂ))
    (hr : range c = range figureEight) (h0 : c 0 = -1) (h1 : c 1 = -1) :
    ¬ ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro hinj
  have hJ : IsPreconnected (Ioo (0 : unitInterval) 1) := isPreconnected_Ioo
  have hK := hJ.image c c.continuous.continuousOn
  have hne : ∀ u ∈ Ioo (0 : unitInterval) 1, (c u).im ≠ 0 := by
    intro u hu hz
    obtain ⟨w, hw⟩ : c u ∈ range figureEight := hr ▸ mem_range_self u
    have he : c u = c 0 := by
      rw [← hw] at hz ⊢
      rw [figureEight_eq_base (Or.inr hz), h0]
    rcases hinj u 0 he with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hu.1.ne' h
    · exact hu.1.ne' h
    · exact hu.2.ne h
  have hpt : ∀ w : unitInterval, (figureEight w).im ≠ 0 →
      ∃ u ∈ Ioo (0 : unitInterval) 1, c u = figureEight w := by
    intro w hw
    obtain ⟨u, hu⟩ : figureEight w ∈ range c := hr.symm ▸ mem_range_self w
    refine ⟨u, ⟨lt_of_le_of_ne u.2.1 fun h => hw ?_, lt_of_le_of_ne u.2.2 fun h => hw ?_⟩, hu⟩
    · rw [← hu, show u = 0 from h.symm, h0]; simp
    · rw [← hu, show u = 1 from h, h1]; simp
  let a : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have ha : (figureEight a).im < 0 := by rw [figureEight_im]; norm_num [a]
  have hb : 0 < (figureEight b).im := by rw [figureEight_im]; norm_num [b]
  obtain ⟨u, hu, hua⟩ := hpt a ha.ne
  obtain ⟨v, hv, hvb⟩ := hpt b hb.ne'
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hK.intermediate_value₂ (mem_image_of_mem c hu)
    (mem_image_of_mem c hv) Complex.continuous_im.continuousOn
    (continuousOn_const (c := (0 : ℝ))) (by rw [hua]; exact ha.le) (by rw [hvb]; exact hb.le)
  exact hne w hw hz

theorem eightEdge_inter_subset {e e' : Fin 3} (h : e ≠ e') :
    eightEdge e ∩ eightEdge e' ⊆ range vert := by
  have key : ∀ z ∈ range figureEight, ∀ e : Fin 3, e ≠ 0 → z ∈ eightEdge e → z = -1 := by
    rintro _ ⟨t, rfl⟩ e he hz
    have hle := figureEight_re_le t
    fin_cases e
    · exact absurd rfl he
    · have := le_re_of_mem_dumbbellEdge_one hz
      linarith
    · exact figureEight_eq_base (Or.inl (le_antisymm hle (re_mem_of_mem_dumbbellEdge_two hz).1))
  rintro z ⟨hz, hz'⟩
  by_cases he : e = 0
  · subst he
    exact mem_range_vert_of_eq (Or.inl (key z hz e' (Ne.symm h) hz'))
  by_cases he' : e' = 0
  · subst he'
    exact mem_range_vert_of_eq (Or.inl (key z hz' e he hz))
  refine dumbbellEdge_inter_subset h ⟨?_, ?_⟩
  · fin_cases e
    · exact absurd rfl he
    · exact hz
    · exact hz
  · fin_cases e'
    · exact absurd rfl he'
    · exact hz'
    · exact hz'

theorem vert_mem_eightEdge_iff (v : Fin 2) (e : Fin 3) :
    vert v ∈ eightEdge e ↔ ∃ i, dumbbellEnds v i = e := by
  by_cases he : e = 0
  · subst he
    fin_cases v
    · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, figureEight_zero⟩⟩
    · refine ⟨?_, fun h => ?_⟩
      · rintro ⟨t, ht⟩
        have := figureEight_re_le t
        rw [ht] at this
        norm_num [vert] at this
      · exfalso; revert h; decide
  · rw [← vert_mem_dumbbellEdge_iff]
    fin_cases e
    · exact absurd rfl he
    · rfl
    · rfl

end Manifold3.PlaneGraph
