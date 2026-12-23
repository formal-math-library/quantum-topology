/-
Weak solutions of an operator with compact resolvent lie in its domain.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic

/-!
# Weak solutions of an operator with compact resolvent

A symmetric operator with a bijective real shift is maximal: a pair orthogonal to its graph in
the sense of a weak solution belongs to the graph.

## Main results

* `SpectralFlow.CompactResolvent.exists_eq_of_forall_inner`: weak solutions are solutions.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}

/-- **Weak solutions are solutions.** -/
theorem exists_eq_of_forall_inner (h : CompactResolvent j T) {v g : 𝓗}
    (hw : ∀ b, ⟪v, T b⟫ = ⟪g, j b⟫) : ∃ a, j a = v ∧ T a = g := by
  obtain ⟨c, hc⟩ := h.exists_bijective
  obtain ⟨a, ha⟩ := hc.2 (g - c • v)
  have hv : j a = v := by
    rw [← sub_eq_zero]
    refine ext_inner_right ℝ fun w => ?_
    obtain ⟨b, rfl⟩ := hc.2 w
    rw [inner_zero_left, inner_sub_left, ← h.symm_sub_smul, ha]
    simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hw b]
    ring
  refine ⟨a, hv, ?_⟩
  rw [_root_.sub_apply, _root_.smul_apply, hv] at ha
  exact sub_left_inj.1 ha

end SpectralFlow.CompactResolvent
