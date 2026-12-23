/-
The embedded diagrams along a deformation of the analytic choices.
-/
import Canon.StatementNotions.SignedPerturbation

/-!
# The diagrams along a deformation by small changes

The complex structure of the surface moves along a deformation, the embedded diagram does not.

## Main results

* `StatementNotions.IsSmallDeformation.isImageDiagram`: the records are records of one diagram.
-/

open FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {E : ℝ → AnalyticDiagram X.orientation} {K : ∀ t, (E t).StructurePath}
  {h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface}

/-- The records along a deformation by small changes are records of one embedded diagram. -/
theorem IsSmallDeformation.isImageDiagram (small : IsSmallDeformation f s K h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) (E 0) (E t) (h t) :=
  let ⟨_, _, _, _, H, _⟩ := small
  (H t ht).1

end StatementNotions
