import Canon.Lemmas.CategoryTheory.SameArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartArrows

/-!
# Arrows to inverse images on charts, naturally

The arrows from a crystal at a point with a smooth algebra to the inverse images of crystals are
the arrows to the derived inverse images of complexes on a chart, naturally in the crystals.

## Main results

* `SatakeTheory.Transforms.haveSameArrows_chartComplex`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint (chartComplex chartRestriction derivedPullback toComplex)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w)

/-- **Arrows to inverse images on charts**, naturally in the crystals. -/
theorem haveSameArrows_chartComplex
    (V : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w)))) :
    HaveSameArrows (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap f)) ⋙ chartRestriction w) V
      (chartComplex b ⋙ derivedPullback (imageMap f m).hom) ((toComplex w).obj V) := by
  obtain ⟨d⟩ := nonempty_map_comp_chartComplex f m
  exact (HaveSameArrows.of_fullyFaithful _ V (toComplex w)).trans
    (.of_iso (Functor.associator _ _ _ ≪≫ d.symm) (Iso.refl _))

end SatakeTheory.Transforms

end
