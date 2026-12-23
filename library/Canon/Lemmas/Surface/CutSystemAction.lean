/-
The action of mapping classes on cut systems, by images of curves.
-/
import Canon.Surface.CutSystem.Action

/-!
# The action of mapping classes on cut systems

There is exactly one action of the mapping class group on cut systems by which the class of each
homeomorphism `f` sends the curves of a cut system to their images under `f`.

## Main results

* `Surface.CutSystem.eq_instMulActionHomeoMod_iff`: the action is the one by images of curves.
* `Surface.CutSystem.instMulActionHomeoMod_one`: a homeomorphism isotopic to the identity acts
  trivially.
-/

open scoped Manifold

namespace Surface.CutSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
  {o : Manifold.Orientation I S} {P : Set S} {g : ℕ}

/-- An action of the mapping classes on cut systems is the one of the library exactly if the class
of each homeomorphism `f` sends the curves of a cut system to their images under `f`. -/
theorem eq_instMulActionHomeoMod_iff (A : MulAction (HomeoMod o P) (CutSystem S g)) :
    A = instMulActionHomeoMod ↔ ∀ (f : homeoGroup o P) (s : CutSystem S g),
      (A.smul (QuotientGroup.mk f) s).curves = CurveClass.map (f : S ≃ₜ S) '' s.curves := by
  constructor
  · rintro rfl f s
    rfl
  · refine fun h => MulAction.ext (funext fun φ => funext fun s => ?_)
    induction φ using QuotientGroup.induction_on with
    | H f => exact CutSystem.ext (h f s)

/-- A homeomorphism isotopic to the identity fixes all cut systems. -/
theorem instMulActionHomeoMod_one (f : homeoGroup o P) (s : CutSystem S g)
    (h : Homeomorph.IsotopicThrough (homeoGroup o P) (f : S ≃ₜ S) 1) :
    instMulActionHomeoMod.smul (QuotientGroup.mk f : HomeoMod o P) s = s :=
  smul_eq_self_of_isotopicThrough h s

end Surface.CutSystem
