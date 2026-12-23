/-
Countably many smooth images of smaller dimension.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Countably many smooth images of smaller dimension

## Main results

* `Skein.dense_compl_iUnion_image_of_contDiffOn`: the dimension count.
-/

open Set Function Metric
open scoped ContDiff Topology

namespace Skein

/-- A countable union of images of open subsets of a finite-dimensional space under continuously
differentiable maps into a space of larger dimension has dense complement. -/
theorem dense_compl_iUnion_image_of_contDiffOn {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ι : Type*} [Countable ι] {f : ι → P → F} {D : ι → Set P}
    (hD : ∀ k, IsOpen (D k)) (hf : ∀ k, ContDiffOn ℝ 1 (f k) (D k))
    (hdim : Module.finrank ℝ P < Module.finrank ℝ F) : Dense (⋃ k, f k '' D k)ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (b := ((Module.finrank ℝ P : ℕ) : ENNReal)) (iSup_le fun k => ?_)
    (by exact_mod_cast hdim)
  refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
  · have hat : ContDiffAt ℝ 1 (f k) q := (hf k q hq).contDiffAt ((hD k).mem_nhds hq)
    obtain ⟨C, t, ht, hlip⟩ := hat.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  · calc dimH (D k) ≤ dimH (univ : Set P) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ P := Real.dimH_univ_eq_finrank _

end Skein
