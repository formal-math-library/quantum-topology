/-
Round spheres of a normed space are isotopic.
-/
import Canon.Surface.Multicurve
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Isotopies of round spheres

In a real normed space any two spheres of positive radii are isotopic by the straight lines between
corresponding points.  In the plane this is an isotopy of simple closed curves that moves and
rescales a circle.

## Main results

* `Surface.isotopicB_sphere`: spheres of positive radii are isotopic.
-/

open Metric Topology

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any two **round spheres** of positive radii are isotopic: each point moves on the straight line
to its image under the similarity that carries the one sphere to the other. -/
theorem isotopicB_sphere (c d : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsotopicB (sphere c r) (sphere d s) := by
  have hk : 0 < s / r := div_pos hs hr
  have ha : ∀ t : unitInterval, (1 - (t : ℝ)) + t * (s / r) ≠ 0 := fun t => by
    rcases t.2.2.lt_or_eq with h | h
    · exact (add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg t.2.1 hk.le)).ne'
    · rw [h, sub_self, zero_add, one_mul]
      exact hk.ne'
  refine ⟨fun q => ((1 - (q.1 : ℝ)) + q.1 * (s / r)) • (q.2 : E) +
    (q.1 : ℝ) • (d - (s / r) • c), by fun_prop, fun t => ?_, fun x => by simp, ?_⟩
  · exact ((Homeomorph.smulOfNeZero _ (ha t)).trans
      (Homeomorph.addRight ((t : ℝ) • (d - (s / r) • c)))).isEmbedding.comp IsEmbedding.subtypeVal
  · have h1 : ∀ x : E, ((1 - ((1 : unitInterval) : ℝ)) + (1 : unitInterval) * (s / r)) • x +
        ((1 : unitInterval) : ℝ) • (d - (s / r) • c) = d + (s / r) • (x - c) := fun x => by
      rw [Set.Icc.coe_one]
      module
    ext y
    simp only [h1, Set.mem_range, mem_sphere_iff_norm, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [add_sub_cancel_left, norm_smul, hx, Real.norm_of_nonneg hk.le, div_mul_cancel₀ _ hr.ne']
    · intro hy
      refine ⟨c + (s / r)⁻¹ • (y - d), ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, hy, Real.norm_of_nonneg (inv_pos.2 hk).le, inv_div,
          div_mul_cancel₀ _ hs.ne']
      · rw [add_sub_cancel_left, smul_inv_smul₀ hk.ne', add_sub_cancel]

end Surface
