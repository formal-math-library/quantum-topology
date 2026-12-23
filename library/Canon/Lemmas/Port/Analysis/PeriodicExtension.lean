import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic functions with prescribed values near an interval

A smooth function can be continued from a short interval to a function of period one that
vanishes on a given closed periodic set apart from the interval.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Port

/-- The parameters that lie in an interval modulo one form a closed set. -/
lemma isClosed_setOf_exists_int_mem_Icc (s f : ℝ) :
    IsClosed {t : ℝ | ∃ k : ℤ, t + k ∈ Icc s f} := by
  have h : {t : ℝ | ∃ k : ℤ, t + k ∈ Icc s f} =
      ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Icc s f) := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, by simp⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp he)
      simp at hk
      exact ⟨-k, by rwa [show t + ((-k : ℤ) : ℝ) = u by push_cast; linarith]⟩
  rw [h]
  exact ((isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed).preimage
    (AddCircle.continuous_mk' 1)

end Port
