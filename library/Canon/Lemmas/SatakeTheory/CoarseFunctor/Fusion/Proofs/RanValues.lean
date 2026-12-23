import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.CommonReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.FamilyValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.LabelledSubsets
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSections

/-!
# Sheaves over the Ran space, read as tuples of sheaves

A quasi-coherent sheaf on a prestack spread over the Ran space of a curve has values at all sets of
labels.  At the sets over a given one, these are read as the restriction of the sheaf to the tuples
with the given labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.ranValues`: the values of sheaves, with given labels.
* `SatakeTheory.CoarseFunctor.ranValues_readTuples`: their readings.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement AlgebraicGeometry LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)
open FurtherNotions (LabelSet ranReading)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The Hecke colours with one cluster, for the sets of labels over a given one. -/
def CommonLabels.overSet (I : LabelSet.{u}) :
    Over I ⥤ CommonLabels.{u + 1} (Fin (I.last + 1)) where
  obj J := ⟨LabelSet.toColour.obj J.left, fun _ _ _ => trivial, fun _ i => J.hom.1 i⟩
  map t := ⟨LabelSet.toColour.map t.left, fun (_ _ : Fin 1) _ i =>
    congrArg (fun f : _ ⟶ I => f.1 i) (Over.w t)⟩
  map_id J := Subtype.ext (LabelSet.toColour.map_id J.left)
  map_comp t t' := Subtype.ext (LabelSet.toColour.map_comp t.left t'.left)

/-- They are those of the new labels without further ones. -/
theorem CommonLabels.post_comp_overSet (Q : NewLabels.{u + 1} 0) :
    Over.post NewLabels.toLabelSet.{u} ⋙ overSet (NewLabels.toLabelSet.obj Q) = over Q :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Subtype.ext
    ((Functor.congr_hom NewLabels.toLabelSet_toColour f.left).trans
      ((Category.id_comp _).trans (Category.comp_id _))))

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (I : LabelSet.{u})

/-- The values of sheaves over the Ran space at the sets of labels over a given one. -/
def ranValues : (QCoh (ranSpread X W) : SSet.{u + 1}) ⊗ nerve (Over I) ⟶
    pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (I.last + 1))))
      (representationFamily.proj X W) :=
  pullback.lift (snd _ _ ≫ nerveMap (CommonLabels.overSet I))
    (_ ◁ nerveMap (Over.forget I) ≫ ranReading X W) (by rfl)

/-- **The values of a sheaf over the Ran space** are read as its restriction to the tuples with the
given labels. -/
theorem ranValues_readTuples :
    ranValues X W I ≫ readTuples X W I.last =
      fst _ _ ≫ underlyingPullback (spreadRange X W (Labels.{u} I.last)) ≫
        constantFamily.ofSections (spreadAlgebras X W I.last) (moduleFamilyProj k) := by
  have h : HasOnePosition ((CommonLabels.overSet I ⋙ CommonLabels.forget _) ⋙
    FactorisationOperad.toFinPtd) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have e := reading_familyReading (p := moduleFamilyProj k) (commonPoints_toOperation X W I.last)
    (commonPoints_algebra X W I.last) (CommonLabels.overSet I) h
      (imagePointsMap_base (LabelSet.toRan_algebra X W) (Over.forget I))
        (f := Prestack.dgPointsMap (spreadRange X W (Labels.{u} I.last)))
          (Prestack.dgPointsMap_algebra _) (z := LabelledOperation.overPoints X W I)
            (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
              (LabelledOperation.overPoints_toRan X W I)
  have e' := whiskerLeft_reading (p := moduleFamilyProj k) LabelSet.colourMarks.hasOnePosition
    (LabelSet.toRan_algebra X W) (Over.forget I) h
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg (· ≫ readTuples X W I.last) (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans (e'.trans (pullback.lift_snd _ _ _).symm)))
  · exact congrArg (fst _ _ ≫ · ≫ _) ((cancel_mono (SSet.Subcomplex.ι _)).1
      ((underlyingMap_ι _ _).trans ((congrArg (_ ≫ ·)
        (LanglandsTheory.sectionsPullback_dgPointsMap _)).trans
          (SSet.Subcomplex.lift_ι _ _).symm)))

end SatakeTheory.CoarseFunctor

end
