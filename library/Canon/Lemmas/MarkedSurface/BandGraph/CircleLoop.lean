/-
The circle as an essential loop of itself.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.Lemmas.Brouwer.Sphere
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The loop of the circle

The circle is an essential loop of itself and no homeomorphism moves it off itself.
-/

open Set
open scoped Manifold

noncomputable section

namespace MarkedSurface.TestLoops

/-- The whole circle is an essential loop of the circle without marked points. -/
theorem isEssentialLoopCurve_circle :
    IsEssentialLoopCurve (𝓡 1) (∅ : Finset Circle) (univ : Set Circle) :=
  range_id (α := Circle) ▸ IsEssentialLoopCurve.of_not_nullhomotopic (ContinuousMap.id Circle)
    Function.injective_id (fun z => ⟨Finset.notMem_empty z, by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty]⟩)
    (Brouwer.not_nullhomotopic_id_sphere (E := ℂ))

/-- The class of the whole circle. -/
def circleLoop : EssentialLoop (𝓡 1) (∅ : Finset Circle) :=
  Quot.mk _ ⟨univ, isEssentialLoopCurve_circle⟩

/-- Its only representative is the whole circle. -/
theorem eq_univ_of_isRepresentative {L : Set Circle} (h : circleLoop.IsRepresentative L) :
    L = univ := by
  obtain ⟨hL, e⟩ := h
  refine (iff_of_eq (congrArg (Quot.lift
    (fun L : {L : Set Circle // IsEssentialLoopCurve (𝓡 1) (∅ : Finset Circle) L} => L.1 = univ)
    ?_) e)).2 rfl
  intro A B h
  obtain ⟨g, -, -, -, hg⟩ := h
  refine propext ⟨fun hA => ?_, fun hB => ?_⟩
  · exact hg.symm.trans ((congrArg (g 1 '' ·) hA).trans
      (image_univ_of_surjective (g 1).surjective))
  · exact image_injective.2 (g 1).injective (hg.trans (hB.trans
      (image_univ_of_surjective (g 1).surjective).symm))

end MarkedSurface.TestLoops

end
