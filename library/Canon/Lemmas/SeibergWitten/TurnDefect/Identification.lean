/-
The turn defect under identifications of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.SeibergWitten.TurnDefect.Turn

/-!
# The turn defect under identifications

The turn defect of a field read in a frame only depends on the derivatives along the frame and
its structure functions.  So where a partial homeomorphism carries one frame to another, the
defect of a field composed with it is the defect of the field.

## Main results

* `SeibergWitten.turnDefect_of_identification`: the defects agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {j : OpenPartialHomeomorph N M} {x : N}

/-- The parts of order zero on forms and functions agree. -/
theorem formBase_of_identification (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source) :
    formBase he' x = formBase he (j x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [formBase_apply, hj.structureFunction_eq (he := he) hx,
    hj.frameDivergence_eq (he := he) hx]

/-- **The defect of a field composed with an identification** is the defect of the field. -/
theorem turnDefect_of_identification (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source)
    {q : M → Fin 3 → ℝ} {q' : N → Fin 3 → ℝ} (hq : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) q (j x))
    (hqq : q' =ᶠ[𝓝 x] q ∘ j) : turnDefect he' q' x = turnDefect he q (j x) := by
  have hval : q' x = q (j x) := hqq.eq_of_nhds
  have hder : ∀ i, frameDeriv e' i q' x = frameDeriv e i q (j x) := fun i => by
    rw [← hj.frameDeriv_comp hx i hq]
    unfold frameDeriv
    rw [hqq.mfderiv_eq]
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [turnDefect_apply, hval, hder, formBase_of_identification (he := he) hj hx]

end SeibergWitten

end
