import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Rational points of the projective line

A section of the projective line over a field is a closed point, determined by its image, and its
complement is an affine line: shears of the coordinates move a coordinate point to it.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial HomogeneousIdeal

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.projectiveLine

/-- A chart is the open where its coordinate does not vanish. -/
theorem opensRange_chart {A : Type u} [CommRing A] (m : Fin 2) :
    (chart A m).opensRange = Proj.basicOpen (grading 1 A) (X m) := by
  change (Spec.map (chartEquiv A m).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 A) (X m) (coordinate_mem 1 A m) one_pos).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

end SatakeTheory.RankOne.AlgebraicGeometry.projectiveLine
