/-
A global frame is positive everywhere or nowhere.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.FrameCalculus

/-!
# Global frames on connected oriented manifolds

The orientation in which a global frame is positive is the orientation of a preconnected manifold
or its opposite, so the frame is positive everywhere once it is positive at one point.

## Main results

* `Manifold.orientation_toBasisAt_eq_of_exists`: the statement.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x}

/-- **A global frame which is positive at one point of a preconnected oriented manifold is
positive at every point.** -/
theorem orientation_toBasisAt_eq_of_exists [PreconnectedSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (hn : finrank ℝ E = n) (o : Orientation I M) {x₀ : M}
    (h₀ : ((he.toBasisAt (mem_univ x₀)).reindex (finCongr hn.symm)).orientation = o.toFun x₀)
    (x : M) :
    ((he.toBasisAt (mem_univ x)).reindex (finCongr hn.symm)).orientation = o.toFun x := by
  let o' : Orientation I M :=
    { toFun := fun y => ((he.toBasisAt (mem_univ y)).reindex (finCongr hn.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation hn
        (fun y => he.toBasisAt (mem_univ y)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous }
  rcases Orientation.eq_or_eq_neg o' o with h | h
  · exact congrArg (fun p : Orientation I M => p.toFun x) h
  · exact absurd ((congrArg (fun p : Orientation I M => p.toFun x₀) h).symm.trans h₀)
      (Module.Ray.ne_neg_self _).symm

end Manifold

end
