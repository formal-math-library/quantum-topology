import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutHomeomorph
import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand

/-!
# The band of a slab

The slab of a cut frame, up to the width two, is a band of the surface along the boundary, and
its core is that of the frame.

## Main definitions

* `Canon.CutFrame.surfaceBand`

## Main results

* `Canon.CutFrame.surfaceBand_core`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  (D : CutFrame S)

/-- The heights up to two in the slab. -/
private def narrow (q : S × Icc (-2 : ℝ) 2) : S × Ioo (-3 : ℝ) 3 :=
  (q.1, ⟨q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
private theorem continuous_narrow : Continuous (narrow (S := S)) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
private theorem injective_narrow : Function.Injective (narrow (S := S)) := fun _ _ h =>
  Prod.ext (congrArg (fun p => p.1) h :) (Subtype.ext (congrArg (fun p => (p.2 : ℝ)) h :))

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
private theorem image_narrow {c : ℝ} (hc : c ≤ 2) :
    narrow '' {q : S × Icc (-2 : ℝ) 2 | |(q.2 : ℝ)| < c} = {p | |(p.2 : ℝ)| < c} := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => hq) fun p hp => ?_
  exact ⟨(p.1, ⟨p.2, abs_le.1 ((le_of_lt hp).trans hc)⟩), hp, rfl⟩

/-- The slab up to the width two, as a band along the boundary. -/
def surfaceBand [T2Space M] [CompactSpace M] (hS : IsClosed S) :
    SurfaceBand (manifoldBoundary 3 M) S where
  band q := D.slab (narrow q)
  isClosedEmbedding := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
    exact (D.isOpenEmbedding.continuous.comp continuous_narrow).isClosedEmbedding
      (D.isOpenEmbedding.injective.comp injective_narrow)
  isOpen_inside := by
    rw [show (fun q => D.slab (narrow q)) '' {q | |(q.2 : ℝ)| < 2} =
      D.slab '' (narrow '' {q : S × Icc (-2 : ℝ) 2 | |(q.2 : ℝ)| < 2}) from
        (image_image _ _ _).symm,
      image_narrow le_rfl]
    exact D.isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const)
  band_zero x := D.slab_zero x
  band_mem_iff _ := D.slab_mem_boundary _

/-- The core of the band is that of the frame. -/
theorem surfaceBand_core [T2Space M] [CompactSpace M] (hS : IsClosed S) :
    (D.surfaceBand hS).core = D.cutCore := by
  show (_ '' _)ᶜ = (D.slab '' _)ᶜ
  rw [← image_narrow (S := S) one_le_two, image_image]
  rfl

end Canon.CutFrame
