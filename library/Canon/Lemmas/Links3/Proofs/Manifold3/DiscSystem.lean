import Canon.Lemmas.Links3.Proofs.Manifold3.CutBands
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem

/-!
# Three-manifolds cut along a system of discs

A system of discs comes with disjoint bands about its discs, and its core is what the open bands
of height one leave. This is the official cutting `Manifold3.IsCutAlong` along the discs.

## Main results

* `Published3.Links.DiscSystem.isCutAlong_core`: the core is a result of cutting along the discs.
* `Published3.Links.DiscSystem.nonempty_homeomorph_core`: so is every other one, up to
  homeomorphism.
-/

open Set Topology LowDimensionalTopology

namespace Published3.Links.DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] (D : LowDimensionalTopology.DiscSystem X)

/-- **The core of a system of discs** is the space cut along the discs. -/
theorem isCutAlong_core : Manifold3.IsCutAlong D.toTwoSidedCut.surface D.core := by
  have h₁ : {p : D.toTwoSidedCut.surface × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1} = univ ×ˢ Ioo (-1) 1 := by
    ext
    simp
  have h : D.core = NormalSurfaces.TorusUniqueness.cutSet D.toTwoSidedCut.collar := by
    refine congrArg compl ?_
    rw [h₁, D.toTwoSidedCut_collar_image]
    simp [abs_lt]
  exact h ▸ isCutAlong_cutSet D.toTwoSidedCut.isCompact D.toTwoSidedCut.isOpenEmbedding
    D.toTwoSidedCut.collar_zero

/-- In a compact space every result of cutting along the discs is homeomorphic to the core. -/
theorem nonempty_homeomorph_core [CompactSpace X] [LocallyConnectedSpace X] {Y : Set X}
    (h : Manifold3.IsCutAlong D.toTwoSidedCut.surface Y) : Nonempty (Y ≃ₜ D.core) := by
  have := D.toTwoSidedCut.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace D.toTwoSidedCut.surface :=
    (isOpenMap_fst.isQuotientMap continuous_fst
      fun x => ⟨(x, (0 : ℝ)), rfl⟩).isCoinducing.locallyConnectedSpace
  exact h.nonempty_homeomorph (isCutAlong_core D)

end Published3.Links.DiscSystem
