/-
Compact Riemann surfaces with boundary as surfaces without open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceFamily

/-!
# Surfaces without open boundaries

All of the boundary of a compact Riemann surface with boundary can be taken to be free.

## Main definitions

* `StatementNotions.OpenModuli.freeSurface`: a compact Riemann surface with free boundary.
-/

open Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

theorem planeI_eq_timesI : planeI = timesI :=
  ContinuousLinearMap.ext fun v => (timesI_apply v).symm

/-- The complex structure of a Riemann surface with boundary is in every chart the multiplication
by `i`. -/
theorem isComplexFamily_of_borderedRiemannSurface (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [BorderedRiemannSurface M] (n : ℕ) :
    IsComplexFamily (n := n) fun _ (x : M) =>
      (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) := by
  rw [planeI_eq_timesI]
  exact ⟨fun _ _ v => timesI_timesI v, contMDiff_timesI⟩

/-- The boundary type without boundaries. -/
abbrev noBoundary (L : Type u) : OpenClosedBoundary L := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- A compact Riemann surface with boundary, whose boundary is free, with constant complex
structure. -/
def freeSurface {L : Type u} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [BorderedRiemannSurface M] [CompactSpace M]
    (hM : ∀ x : M, (connectedComponent x ∩ (𝓡∂ 2).boundary M).Nonempty)
    (label : (𝓡∂ 2).boundary M → L) (hl : IsLocallyConstant label) (n : ℕ) :
    SurfaceFamily (noBoundary L) (noBoundary L) n where
  numClosed_in := rfl
  numClosed_out := rfl
  carrier := M
  J _ _ := planeI
  isComplexFamily := isComplexFamily_of_borderedRiemannSurface M n
  incoming := Fin.elim0
  isCollar_incoming i := i.elim0
  tendsto_incoming i := i.elim0
  incoming_ne i := i.elim0
  outgoing := Fin.elim0
  isCollar_outgoing i := i.elim0
  tendsto_outgoing i := i.elim0
  outgoing_ne i := i.elim0
  radius_le_radius i := i.elim0
  isCompact_core b := by
    refine IsClosed.isCompact (isClosed_compl_iff.2 ?_)
    convert isOpen_empty
    simp only [union_empty_iff, iUnion_eq_empty]
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  nonempty_freeBoundary := hM
  label := label
  isLocallyConstant_label := hl
  label_incoming i := i.elim0
  label_outgoing i := i.elim0

end StatementNotions.OpenModuli

end
