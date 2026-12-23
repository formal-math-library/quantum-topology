import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.ForgetMarks

/-!
# Sheaves over finite subsets with marks, at sets of labels with marks

A sheaf on the maps from neighbourhoods of finite subsets of a curve with marked points has values
at the Hecke colours with one cluster of labels, some of them marked.  These are its restrictions to
the tuples of points with these labels, and they are natural in families of sets of labels with
marks.  For a sheaf without marks they are its values at the sets of labels alone.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.LabelMarks`: the families of sets of labels with marks.
* `SatakeTheory.LabelMarks.reading`: the values of a sheaf.
* `SatakeTheory.LabelMarks.toSpread_reading`: those of a sheaf without marks.
* `SatakeTheory.LabelMarks.lift_const_reading`: the value at a set of labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral
open FurtherNotions (LabelSet)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

/-- Marked labels of a family of sets of labels. -/
structure LabelMarks {D : Type (u + 1)} [Category.{0} D] (F : D ⥤ LabelSet.{u}) (ι : Type u) where
  /-- The marked labels. -/
  mark (d : D) : ι → Fin ((F.obj d).last + 1)
  /-- The maps keep them. -/
  map_mark {d d' : D} (f : d ⟶ d') (i : ι) : (F.map f).1 (mark d i) = mark d' i

namespace LabelMarks

variable {D : Type (u + 1)} [Category.{0} D] {F : D ⥤ LabelSet.{u}} {ι : Type u}
  (m : LabelMarks F ι)

/-- The marked labels of the colours. -/
def colourMarks : ColourMarks (F ⋙ LabelSet.toColour) ι where
  hasOnePosition := ⟨fun _ => rfl, fun _ _ => rfl⟩
  isHecke _ _ := rfl
  cluster _ _ _ _ := trivial
  mark d _ := m.mark d
  label_mark f _ _ _ i := m.map_mark f i

variable (F) in
/-- The diagonals keep all labels. -/
theorem keepsAllLabels : KeepsAllLabels (ColourMarks.besideAlong (F ⋙ LabelSet.toColour)) :=
  ColourMarks.keepsLabels fun f _ _ _ => (F.map f).2

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The values of a sheaf with marks** at the sets of labels. -/
def reading : (Prestack.QCoh (markedSpread X W ι) : SSet.{u + 1}) ⊗ nerve D ⟶
    representationFamily X W :=
  SatakeTheory.reading (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) m.colourMarks.hasOnePosition
    (m.colourMarks.toRan X W (keepsAllLabels F)) (m.colourMarks.toRan_algebra X W _)

/-- They lie over the colours with these labels. -/
theorem reading_proj : m.reading X W ≫ representationFamily.proj X W =
    snd _ _ ≫ nerveMap (F ⋙ LabelSet.toColour) :=
  rfl

/-- **The values of a sheaf without marks** are those at the sets of labels alone. -/
theorem toSpread_reading :
    Prestack.underlyingPullback (markedSpread.toSpread X W ι) ▷ _ ≫ m.reading X W =
      _ ◁ nerveMap F ≫ FurtherNotions.ranReading X W := by
  have e : m.colourMarks.toRan X W (keepsAllLabels F) ≫
      Prestack.dgPointsMap (markedSpread.toSpread X W ι) =
        imagePointsMap LabelSet.toColour (colourOperations X W) F ≫ LabelSet.toRan X W := by
    refine (m.colourMarks.toRan_toSpread _ (LabelSet.colourMarks.precomp F)).trans ?_
    refine (congrArg (· ≫ _) (LabelSet.colourMarks.imagePointsMap_toRan
      LabelSet.keepsAllLabels F (keepsAllLabels F)).symm).trans (Category.assoc _ _ _)
  refine (whiskerRight_reading (moduleFamilyProj k) m.colourMarks.hasOnePosition
    (Prestack.underlyingPullback (markedSpread.toSpread X W ι)) rfl _ _
      (c := Prestack.dgPointsMap (markedSpread.toSpread X W ι)) ?_).trans (Eq.symm
        ((whiskerLeft_reading _ _ _ F m.colourMarks.hasOnePosition).trans ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
      (m.colourMarks.toRan_algebra X W _))
  · congr 1
    exact e.symm

/-- **The value at a set of labels** is the restriction to the tuples with these labels. -/
theorem lift_const_reading (d : D) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm d)) ≫ m.reading X W =
      Prestack.underlyingPullback (spreadMarked X W fun i => (⟨m.mark d i⟩ : Labels (F.obj d).last))
        ≫ fromSpreadSheaves X W (F.obj d).last ≫ (fibre _ _).ι := by
  have hr : ∀ s : Fin (FactorisationOperad.toFinPtd.obj
      ((F ⋙ LabelSet.toColour).obj d)).card, s = (0 : Fin 1) :=
    fun _ => Subsingleton.elim (α := Fin 1) _ _
  let n := (F.obj d).last
  let u (i : ι) : Labels.{u} n := ⟨m.mark d i⟩
  have hi : identityPoints (g := F ⋙ LabelSet.toColour) (colourOperations X W) d (0 : Fin 1) ≫
      m.colourMarks.toRan X W (keepsAllLabels F) =
        colourPoints.toDgPoints X W n ≫ Prestack.dgPointsMap (spreadMarked X W u) :=
    (m.colourMarks.identityPoints_toRan d (0 : Fin 1) (oneLabels n true) _).trans
      (congrArg (· ≫ Prestack.dgPointsMap (spreadMarked X W u)) (colourSpread_oneOperation X W n))
  have hj : (colourPoints.toDgPoints X W n ≫ Prestack.dgPointsMap (spreadMarked X W u)) ≫
      Prestack.dgPoints.algebra _ = pullback.snd _ _ ≫ colourAlgebras X W := by
    rw [Category.assoc, Prestack.dgPointsMap_algebra, colourPoints.toDgPoints_algebra]
  refine (SatakeTheory.lift_const_reading m.colourMarks.hasOnePosition
    (m.colourMarks.toRan_algebra X W _) d hr).trans (Eq.trans ?_
      (underlyingPullback_ofSections (π := FactorisationOperad.toFinPtd) hr (spreadMarked X W u)
        (colourPoints.toDgPoints X W n) (colourPoints.toDgPoints_algebra X W n) hj).symm)
  congr 1

end LabelMarks

end SatakeTheory

end
