import Canon.Lemmas.Port.Analysis.SmallDisplacement
import Canon.Lemmas.Port.Manifold.Link.Motion

/-!
# Pushing one curve onto a nearby one in a window

Two families of curves in a vector space that start at one immersed curve and differ only near one
parameter are carried onto each other, at times near the start, by displacements with small
derivative and support near the point. In an embedded window these give motions of the manifold.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Port

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Smoothness on an open set and a cut-off supported in it give smoothness on the line. -/
lemma contDiff_bump_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : ℝ → ℝ}
    {f : ℝ → G} {S : Set ℝ} (hκ : ContDiff ℝ ∞ κ) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hsupp : tsupport κ ⊆ S) : ContDiff ℝ ∞ fun t => κ t • f t :=
  contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ S
    · exact hκ.contDiffAt.smul (hf.contDiffAt (hS.mem_nhds ht))
    · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds fun h => ht (hsupp h)] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]

end Port
