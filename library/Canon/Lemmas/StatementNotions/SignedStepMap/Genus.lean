/-
The genus under changes of the analytic choices.
-/
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallDeformation

/-!
# The genus under changes of the analytic choices

A change of the complex structure and the path keeps the embedded diagram.

## Main results

* `StatementNotions.genus_eq_of_isSignedPerturbation`: the genus stays.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}

/-- The genus stays when the analytic choices change. -/
theorem genus_eq_of_isSignedPerturbation (h : IsSignedPerturbation o o' e) :
    n'.diagram.genus = n.diagram.genus := by
  induction h with
  | count => rfl
  | unchanged small => exact (small.isImageDiagram (Set.right_mem_Icc.2 zero_le_one)).1
  | trans _ _ _ _ ih ih' => exact ih'.trans ih

end StatementNotions
