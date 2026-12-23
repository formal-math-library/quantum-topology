/-
Transverse curves leave the chain of a brane, also if it comes back to the Lagrangian.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.SkeinCount.Shift.Number

/-!
# Shifted curves and branes with a film

* `SkeinsOnBranes.BraneFamily.IsTransverse.leavesChain`: transverse curves that are holomorphic
  along their boundary leave the chain there.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {u : NodalMap E X}

/-- **Transverse curves leave the chain at their boundary**, if they are holomorphic along it for a
compatible `J`. -/
theorem IsTransverse.leavesChain (h : B.IsTransverse s u)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hB : B.IsCompatible s J) (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier)) :
    u.LeavesChain B s := by
  refine NodalMap.leavesChain_of_isHolomorphicOn h.1 (fun p hp w hw => by_contra fun hw' => ?_)
    (fun p hp m hm => ((h.2.1 p hp).2 m hm).1) hB.isTamed hB.exists_form_eq hu
  obtain ⟨m, hm⟩ := h.1 hp
  refine ((h.2.1 p hp).2 m hm).2 w ⟨hw', subset_closure ⟨hw', hw.symm.trans hm.symm, fun h0 => ?_⟩⟩
  exact ((h.2.1 p hp).2 m hm).1.ne_zero 1
    ((congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _))

end SkeinsOnBranes.BraneFamily
