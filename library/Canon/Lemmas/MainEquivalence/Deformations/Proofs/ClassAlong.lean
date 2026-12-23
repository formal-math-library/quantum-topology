import Canon.Lemmas.LanglandsSpectral.LS.ShiftEvaluation
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Deformations.DeformationClass
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares

/-!
# Classes along deformations of a point

The slice under a deformation of a point is a derived point, and the slice under its closed point is
the slice under the point.  So a map with coefficients over the latter may be the class of a sheaf.

## Main definitions

* `SatakeTheory.MainEquivalence.IsClassAlong`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne Functor.OplaxMonoidal
open SSet (edgeClass Quasicategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {K : CommAlgCat.{u} k}

/-- A map with coefficients over the slice under a point is **the class along a deformation** of the
point: over the closed point of the slice under the deformation, as a derived point, it is the class
of the deformation of the sheaf. -/
def IsClassAlong (d : ShiftDeformation K (Fin 1 → K) σ) {M : ColoursQCoh hm Y}
    {L : ColoursQCoh hm (pointSlice Y σ)}
    (f : (pullbackColourMap hm (pointSlice.toBase Y σ)).obj M ⟶
      (pullbackColourMap hm (pointSlice.toBase Y σ)).obj M ⊗ L) : Prop :=
  ∃ (e : SSet.Edge (resolvedDGPoint d.point).1.1 σ)
    (D : DerivedPoint hm (pointSlice Y (resolvedDGPoint d.point).1.1))
    (u : D.base ⟶ pointSlice Y σ)
    (hu : u ≫ pointSlice.toBase Y σ = D.baseIncl ≫ pointSlice.toBase Y _)
    (l : (pullbackColourMap hm u).obj L ≅ D.baseTriangle.degree),
    edgeClass e = d.map ∧ D.point = altSlice.edgeVertex _ e ∧
      (Hom.points u).app _ (pointSlice.identityPoint _ D.point) = pointSlice.identityPoint Y σ ∧
        IsDeformationClass D.baseTriangle (pullbackColourMap hm (toPoint _))
          (M := (pullbackColourMap hm (pointSlice.toBase Y _)).obj M)
          ((pullbackSquare hm hu).hom.app M ≫ (pullbackColourMap hm u).map f ≫ δ _ _ _ ≫
            ((pullbackSquare hm hu).inv.app M ⊗ₘ l.hom))

end SatakeTheory.MainEquivalence

end
