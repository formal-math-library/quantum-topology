/-
Smooth maps into zero sets of submersions.
-/
import Canon.Lemmas.Manifold.SubmersiveLevelSet

/-!
# Maps into zero sets of submersions

The smooth structure of a submersive level set is the one of a subset of the ambient space.

## Main results

* `Manifold.IsSubmersiveLevelSet.contMDiffAt_of_val`: smoothness of maps into the level set.
-/

open Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.IsSubmersiveLevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Set E} {G : E → F} {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A continuous map into a submersive level set is smooth where its composite with the
inclusion is. -/
theorem contMDiffAt_of_val (h : IsSubmersiveLevelSet S G)
    (hE : finrank ℝ E = n + finrank ℝ F) {f : M → S} {x : M} (hc : ContinuousAt f x)
    (hf : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (f y : E)) x) :
    letI := h.chartedSpace hE
    ContMDiffAt I (𝓡 n) ∞ f x := by
  let _ := h.chartedSpace hE
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  set d := Classical.choice (h.nonempty_sliceData hE (f x)) with hd
  refine (d.proj.contDiff.contMDiff.contMDiffAt.comp x hf).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  rfl

end Manifold.IsSubmersiveLevelSet

end
