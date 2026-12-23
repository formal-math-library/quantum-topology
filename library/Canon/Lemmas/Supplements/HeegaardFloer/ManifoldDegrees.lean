/-
Degrees that diffeomorphisms keep are the same for all diagrams of a manifold.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Degrees of diagrams and of manifolds

Two diagrams of one manifold are diagrams of manifolds that the identity carries to one another.  So
degrees that orientation preserving diffeomorphisms keep are the same for all diagrams of a manifold,
and an absolute grading is given by the other conditions.

## Main results

* `Supplements.hasManifoldDegrees_of_hasInvariantDegrees`: invariant degrees are the same for all
  diagrams of a manifold.
* `Supplements.isAbsoluteGrading_of_hasInvariantDegrees`: the conditions that are left.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer

noncomputable section

namespace Supplements

variable {deg : DegreeFamily}

/-- Degrees that orientation preserving diffeomorphisms keep are the same for all diagrams of a
manifold: take the identity. -/
theorem hasManifoldDegrees_of_hasInvariantDegrees (h : HasInvariantDegrees deg) :
    HasManifoldDegrees deg := fun {Y} _ _ _ _ _ _ _ s D D' =>
  h (Diffeomorph.refl (𝓡 3) Y ∞) s s D D' (Manifold.Orientation.Preserves.id _) <|
    Quotient.inductionOn s fun u => ⟨u.1, u.2, u.1, u.2, rfl, rfl, fun q =>
      (DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := q)) (u.1 q)).symm⟩

/-- An absolute grading is given by degrees that lift the relative gradings, are invariant, vanish at
the bottom of the three-sphere and are shifted by cobordisms. -/
theorem isAbsoluteGrading_of_hasInvariantDegrees (lifts : HasLiftedDegrees deg)
    (invariant : HasInvariantDegrees deg) (sphere : HasSphereBottomZero deg)
    (cobordisms : HasCobordismDegrees deg) : IsAbsoluteGrading deg :=
  ⟨⟨lifts, hasManifoldDegrees_of_hasInvariantDegrees invariant, sphere, cobordisms⟩, invariant⟩

end Supplements

end
