/-
The open cube of space.
-/
import Canon.RibbonGraph.Boundary

/-!
# The open cube of space
-/

open Set Metric
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The open cube is an open set of space. -/
theorem isOpen_openCube : IsOpen openCube := by
  have h : openCube = (fun p : ℝ × ℝ × ℝ => p.1) ⁻¹' Ioo 0 1 ∩
      ((fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Ioo 0 1 ∩ (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo 0 1) := by
    ext p
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, mem_inter_iff,
      mem_preimage]
    tauto
  rw [h]
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))

end RibbonGraphB
