import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineOverlap
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.BaseDerivation
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SplitThickening

/-!
# Derived points are split first-order thickenings

The closed point of a derived point is a point, so a derived point is a split first-order thickening
of it.

## Main definitions

* `SatakeTheory.MainEquivalence.derivedThickening`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)

/-- The closed point of a derived point is a point. -/
theorem isPointwiseEquivalence_toPoint_base : IsPointwiseEquivalence (toPoint D.base) := by
  have := pointSlice.quasicategory_base O
  refine isPointwiseEquivalence_of_isStronglyInitial _
    (HomInitial.isStronglyInitial_identity D.point) ?_
  have h := congrArg (O.proj.app _) (pointSlice.toBase_identityPoint O D.point)
  exact h ▸ D.initial_proj

/-- **Derived points** as split first-order thickenings of the point. -/
def derivedThickening : SplitThickening hm O where
  closed := D.base
  incl := D.baseIncl
  leftFibrations_incl := pointSlice.leftFibrations_points O D.point
  isAffineMorphism_incl := isAffineMorphism_pointSlice_toBase O D.point D.exists_initial
  base := point k
  retraction := toPoint O
  isPointwiseEquivalence_comp := isPointwiseEquivalence_toPoint_base D
  push := D.basePush
  adj := D.baseAdj
  isIso_projectionMap :=
    (exists_affineProjection hm D.baseIncl (pointSlice.leftFibrations_points O D.point)
      (isAffineMorphism_pointSlice_toBase O D.point D.exists_initial)).choose_spec.choose_spec
  triangle := D.baseTriangle
  isDerivation := D.isDerivation_baseTriangle

end SatakeTheory.MainEquivalence

end
