import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.MarkedReading
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# Sheaves with marks at colours with fixed further labels

Let `Q` be a set of labels.  A sheaf over the finite subsets of a curve with marks for `Q` has
values at the colours whose labels are the union of a set `J` with `Q`, naturally in `J`.  These are
its restrictions to the tuples of points with these labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.NewLabels.furtherReading`: the values.
* `SatakeTheory.NewLabels.exists_furtherReading_value`: those at one set of labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels wholeObj)
open FurtherNotions (LabelSet)
open LanglandsStatement.HeckeActionOperad (rightLabel)

noncomputable section

namespace SatakeTheory

namespace NewLabels

/-- The labels as a set of labels. -/
def toLabelSet : NewLabels.{u + 1} 0 ⥤ LabelSet.{u} where
  obj Q := ⟨Q.card⟩
  map f := ⟨Hom.label f, Hom.surjective f⟩

/-- Their colours are the Hecke colours with one cluster. -/
theorem toLabelSet_toColour : toLabelSet ⋙ LabelSet.toColour.{u} = colour := by
  refine Functor.hext (fun Q => rfl) fun Q Q' f => HEq.symm
    (heq_diagonal rfl rfl _ (Hom.surjective f) (fun _ => rfl) fun a b h i j hij => ?_)
  obtain rfl : i = j := Fin.ext hij
  rfl

variable (Q : NewLabels.{u + 1} 0)

/-- The fixed further labels are marked. -/
def furtherMarks :
    LabelMarks (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ toLabelSet) (Labels.{u} Q.card) where
  mark J i := rightLabel J.card Q.card i.down
  map_mark _ _ := union_map_right _ _

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The values of a sheaf with marks** at the colours with fixed further labels. -/
def furtherReading :
    (Prestack.QCoh (markedSpread X W (Labels.{u} Q.card)) : SSet.{u + 1}) ⊗ nerve (NewLabels 0) ⟶
      pullback (representationFamily.proj X W)
        (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)) :=
  pullback.lift ((furtherMarks Q).reading X W) (snd _ _) (((furtherMarks Q).reading_proj X W).trans
    (congrArg (fun F => snd _ _ ≫ nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ F))
      toLabelSet_toColour))

/-- They lie over the sets of labels. -/
theorem furtherReading_snd : furtherReading Q X W ≫ pullback.snd _ _ = snd _ _ :=
  pullback.lift_snd _ _ _

/-- **The values at one set of labels** are the restrictions to the tuples with these and the
further labels. -/
theorem exists_furtherReading_value (J : NewLabels.{u + 1} 0) :
    ∃ E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} (J.card + Q.card + 1))) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X W)
          (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) (nerveEquiv.symm J),
      IsEquivalence E ∧ E ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
        fromSpreadSheaves X W (J.card + Q.card + 1) ≫ (fibre _ _).ι ∧
      lift (𝟙 _) (SSet.const (nerveEquiv.symm J)) ≫ furtherReading Q X W =
        Prestack.underlyingPullback (spreadMarked X W fun i : Labels.{u} Q.card =>
          (⟨rightLabel J.card Q.card i.down⟩ : Labels.{u} (J.card + Q.card + 1))) ≫
            E ≫ (fibre _ _).ι := by
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)))
    (s := nerveEquiv.symm J) (v := nerveEquiv.symm (wholeObj.{u} (J.card + Q.card + 1)))
    (ComposableArrows.ext₀ rfl)
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have hE := isEquivalence_fromSpreadSheaves X W (J.card + Q.card + 1)
  have := hE.2.1
  have h : (fromSpreadSheaves X W (J.card + Q.card + 1) ≫ i.inv) ≫ (fibre _ _).ι ≫
      pullback.fst _ _ = fromSpreadSheaves X W (J.card + Q.card + 1) ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← hi, i.inv_hom_id_assoc]
  have h' : (fromSpreadSheaves X W (J.card + Q.card + 1) ≫ i.inv) ≫ (fibre _ _).ι ≫
      pullback.snd _ _ = SSet.const (nerveEquiv.symm J) :=
    (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
  refine ⟨fromSpreadSheaves X W _ ≫ i.inv, hE.comp (isEquivalence_of_isIso i.inv), h,
    pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, h]
    exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((furtherMarks Q).lift_const_reading X W J)
  · rw [Category.assoc, Category.assoc, Category.assoc, furtherReading_snd, h']
    exact (lift_snd _ _).trans (comp_const _ _).symm

end NewLabels

end SatakeTheory

end
