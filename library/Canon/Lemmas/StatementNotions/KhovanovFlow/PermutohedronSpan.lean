/-
The span of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# The span of a permutohedron

The differences of the points of a permutohedron span its tangent vectors.
-/

open Finset Topology Filter

namespace StatementNotions.KhovanovFlow

/-- The differences of the points of the permutohedron on `S` span the tangent vectors. -/
theorem vectorSpan_permutohedron {ι : Type*} (S : Finset ι) :
    vectorSpan ℝ (permutohedron S) = tangent S := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun u hu => ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_mem_tangent hx hy
  have hc := faceCenter_mem (empty_subset S)
  have h := eventually_add_mem_permutohedron hc
  have hl : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Continuous fun t : ℝ => t • u := by fun_prop
    exact (h₁.tendsto' 0 0 (zero_smul ℝ u)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht₀⟩ := ((hl.eventually h).and self_mem_nhdsWithin).exists
  have h₁ : ∀ T ⊆ S, slack (faceCenter S ∅) T = 0 → 0 ≤ ∑ i ∈ T, (t • u) i := fun T hT h0 => by
    rcases eq_or_ne T ∅ with rfl | hT₀
    · rw [sum_empty]
    rcases eq_or_ne T S with rfl | hTS
    · exact ((tangent T).smul_mem t hu).2.ge
    · exact absurd (half_le_slack_faceCenter hT hT₀ hT₀ hTS) (by rw [h0]; norm_num)
  have h₂ := (vectorSpan ℝ (permutohedron S)).smul_mem t⁻¹
    (vsub_mem_vectorSpan ℝ (ht ((tangent S).smul_mem t hu) h₁) hc)
  rwa [vsub_eq_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt ht₀), one_smul] at h₂

end StatementNotions.KhovanovFlow
