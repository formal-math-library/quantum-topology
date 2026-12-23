import Canon.Lemmas.CategoryTheory.Monoidal.PushFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleEntries

/-!
# Colours over tuples as framed sheaves

Let `x` be a point of a proper curve.  Sheaves on the framed prestack of the sets of `x` and the
entries of a tuple have a pushforward to that of all finite subsets that contain `x`, which is left
adjoint to pullback.  So sheaves on the prestack of tuples with a map to `W` from the neighbourhood
of the entries give framed sheaves.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.hasPush_tuples`: the pushforward of colours.
* `SatakeTheory.CoarseFunctor.tuplesPush`: the pushforward of sheaves, with
  `SatakeTheory.CoarseFunctor.tuplesPushAdjunction`.
* `SatakeTheory.CoarseFunctor.framedColours`: the framed sheaves.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack InfinityCat LanglandsSpectral.RankOne LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] Hom.monoid Hom.commMonoid

namespace FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections}

/-- The union of a subset with itself. -/
theorem toAll_mul_self (A : FramedFamily x) : toAll A * toAll A = toAll A := by
  refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
  ext R n
  exact Subtype.ext (Subtype.ext (Set.union_self _))

variable (x) (ι : Type u) [Finite ι] [Nonempty ι]

/-- Addition of points to the point and the entries of tuples. -/
theorem isAdjointableMap_toAll_tuples [CharZero k] [IsProper X.hom] :
    IsAdjointableMap (toAll (withPoint x (.tuples X ι))).hom :=
  .toKind (U := subsetsContaining x)
    ((isAdjointable_point x).union (SubsetFamily.isAdjointable_tuples X ι)) (withPoint x _).property

variable {x} {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- Forgetting the frame and the point. -/
def forgetTuples : (framedSpreads x e he).obj (withPoint x (.tuples X ι)) ⟶ spreadPrestack X W ι :=
  forgetPoint x e he (.tuples X ι) ≫ (tuplesSpreadIso X W ι).hom

end FramedFamily

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : (algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) (ι : Type u) [Finite ι] [Nonempty ι]

/-- **Sheaves over tuples have pushforwards** to the framed prestack of all finite subsets. -/
theorem hasPush_tuples [SSet.Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (c : ColoursQCoh hm ((framedSpreads x e he).obj (FramedFamily.withPoint x (.tuples X ι)))) :
    HasPush (framedPullbacks hm e he) (FramedFamily.toAll _) c (toColours hm _) :=
  FramedConvolution.hasPush e he hm (FramedFamily.isAdjointableMap_toAll_tuples x ι) c

/-- **The pushforward of sheaves over tuples** to the framed prestack of all finite subsets. -/
def tuplesPush : StableHomotopy (isStableCategory_qcoh
    ((framedSpreads x e he).obj (FramedFamily.withPoint x (.tuples X ι)))) ⥤
      StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x))) :=
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  toColours hm _ ⋙ pushFunctor (F := framedPullbacks hm e he) (hasPush_tuples e he ι hm)

/-- **Pushforward is left adjoint to pullback.** -/
def tuplesPushAdjunction : tuplesPush e he ι ⊣
    hoPull ((framedSpreads x e he).map (FramedFamily.toAll _)) :=
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let A := FramedFamily.withPoint x (.tuples X ι)
  let T := toColours hm ((framedSpreads x e he).obj A)
  let d := (framedSpreads x e he).map (FramedFamily.toAll A)
  let adj := pushAdjunction (F := framedPullbacks hm e he) (hasPush_tuples e he ι hm)
  (T.asEquivalence.toAdjunction.comp adj).ofNatIsoRight
    ((Functor.isoWhiskerRight (toColoursPull hm d).symm T.inv) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (hoPull d) T.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)

/-- **Sheaves on the prestack of tuples as framed sheaves.** -/
def framedColours : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W ι)) ⥤
    StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x))) :=
  hoPull (FramedFamily.forgetTuples ι e he) ⋙ tuplesPush e he ι

end SatakeTheory.CoarseFunctor

end
