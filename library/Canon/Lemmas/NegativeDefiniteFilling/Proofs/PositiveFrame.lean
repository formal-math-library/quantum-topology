/-
Positive frames of closed oriented three-manifolds.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame

/-!
# Positive frames

By Stiefel's theorem a closed oriented three-manifold has a positive frame, to which the frames of
collars and bicollars are completed.

## Main results

* `FloerAnalysis.exists_isPositiveFrame`: the frame.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A closed oriented three-manifold has a positive frame. -/
theorem exists_isPositiveFrame (K : BordismB.ClosedOrientedManifold 3) :
    ∃ e : ∀ y : K.carrier, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y,
      IsPositiveFrame K.orientation e :=
  ⟨_, isPositiveFrame_frameMap (Classical.choice
    (InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace K.orientation))⟩

end FloerAnalysis

end
