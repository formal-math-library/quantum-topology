/-
What the open band about a collared surface leaves is the space cut along the surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscBand
import Canon.Manifold3.CutAlong

/-!
# The complement of the band about a collared surface

The proofs on Waldhausen's theorem cut a space along a compact set with a collar, a
`Canon.TwoSidedCut`, by `LowDimensionalTopology.Tower.cutOff`: they take the open band of the collar away.
This is the official cutting `Manifold3.IsCutAlong`, along compact sets of a Hausdorff space.

## Main results

* `Published3.Links.isCutAlong_iff_exists_cutOff`: the two notions agree along compact sets.
-/

open Set Topology

namespace Published3.Links

variable {M : Type} [TopologicalSpace M]

/-- What the open band about a collared set leaves, in the form of the official notion. -/
theorem cutOff_eq (C : Canon.TwoSidedCut M) :
    LowDimensionalTopology.Tower.cutOff C = (C.collar '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  rw [LowDimensionalTopology.Tower.cutOff, univ_prod]
  rfl

/-- **Cutting along a collared surface.**  Let `S` be a compact subset of a Hausdorff space.  The
subset `X` is the space cut along `S` exactly when some collar of `S` leaves it off its open
band. -/
theorem isCutAlong_iff_exists_cutOff [T2Space M] {S X : Set M} (hS : IsCompact S) :
    Manifold3.IsCutAlong S X ↔
      ∃ C : Canon.TwoSidedCut M, C.surface = S ∧ LowDimensionalTopology.Tower.cutOff C = X := by
  constructor
  · rintro ⟨c, hc, h0, -, rfl⟩
    exact ⟨⟨S, c, hS, hc, h0⟩, rfl, cutOff_eq _⟩
  · rintro ⟨C, rfl, rfl⟩
    refine ⟨C.collar, C.isOpenEmbedding, C.collar_zero, ?_, cutOff_eq C⟩
    have h := LowDimensionalTopology.Tower.isClosed_closedBand C
    rw [LowDimensionalTopology.Tower.closedBand, univ_prod] at h
    exact h

end Published3.Links
