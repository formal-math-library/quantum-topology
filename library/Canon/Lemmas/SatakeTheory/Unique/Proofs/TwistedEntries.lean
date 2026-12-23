import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistMarkedValue
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryPoint
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# The values of twisted points at the entries of a tuple

A point of `W` on the formal neighbourhood of a tuple has a value at each entry.  After the twist by
a map `τ` from the curve to `V` the value is moved by the action of the value of `τ` at the entry.

## Main results

* `SatakeTheory.markedPoint_curve`: the point of the curve at an entry.
* `SatakeTheory.twistPoints_entryValue`: the value of a twisted point at an entry.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement
open LanglandsTheory.RanTuples (Labels powerIncidenceMap)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- The point of the curve of an incidence with a tuple does not change in the incidence over the
operations. -/
theorem powerIncidenceMap_point : (powerIncidenceMap X n).left ≫ operationIncidencePoint X =
    (incidencePoint X (Labels.{u} n)).left := by
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).trans
    (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ (range_incidencePointPairs_le X _)).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Eq.trans ?_ (lift_fst _ _).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    exact Category.assoc _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (Eq.trans ?_ (lift_snd _ _).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
    exact Category.comp_id _

variable {n} {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)

/-- The point of the curve at a marked point is the entry of the tuple. -/
theorem markedPoint_curve (i : Fin (n + 1)) :
    pointMark X W n i ≫ operationIncidencePoint X = wholeIdentity X W n ≫
      colourPoints.toSpread X W n ≫
        Prestack.Hom.points (spreadProj X W _ ≫ Tori.entryPoint X ⟨i⟩) := by
  rw [markedPoint_eq_entry, Category.assoc, Category.assoc, Category.assoc,
    powerIncidenceMap_point]
  refine congrArg (wholeIdentity X W n ≫ ·) ?_
  have h : colourPoints.toSpread X W n ≫ Prestack.Hom.points (spreadProj X W (Labels.{u} n)) =
      colourPoints.toTuples X W n :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Over.w (LanglandsTheory.RanTuples.spreadRestriction X W n))).trans (pullback.lift_snd _ _ _))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).symm

variable (W) in
/-- The points of the values of a map at the points over the colour. -/
theorem wholeIdentity_dgPointsMap {Y : Prestack k} (f : spreadPrestack X W (Labels.{u} n) ⟶ Y) :
    (wholeIdentity X W n ≫ colourPoints.toDgPoints X W n ≫ Prestack.dgPointsMap f) ≫
        (Prestack.dgPoints Y).ι ≫ fst _ _ =
      wholeIdentity X W n ≫ colourPoints.toSpread X W n ≫ Prestack.Hom.points f := by
  refine ((Category.assoc _ _ _).trans (congrArg (wholeIdentity X W n ≫ ·) ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_point f)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Prestack.Hom.points f) (colourPoints.toDgPoints_point X W n))

variable (n)
  (ha : (representationTwist X m τ).left ≫ representationPoints.toAlgebras X W =
    representationPoints.toAlgebras X W)
  (hω : dgPointsOverMap (representationTwist X m τ).left ha ≫
      pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W =
    pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W)

/-- **The value of a twisted point at an entry** is moved by the value of the twist. -/
theorem twistPoints_entryValue (i : Fin (n + 1)) :
    LanglandsTheory.twistPoints X m τ n ha hω ≫ wholeIdentity X W n ≫
        colourPoints.toDgPoints X W n ≫ Prestack.dgPointsMap (Tori.entryValue X W ⟨i⟩) =
      wholeIdentity X W n ≫ colourPoints.toDgPoints X W n ≫ Prestack.dgPointsMap
        (Prestack.prod.lift (Tori.entryValue X W ⟨i⟩)
          ((spreadProj X W _ ≫ Tori.entryPoint X ⟨i⟩) ≫ τ) ≫ centralActionMap m) := by
  have halg : ∀ {Y : Prestack k} (f : spreadPrestack X W (Labels.{u} n) ⟶ Y),
      (wholeIdentity X W n ≫ colourPoints.toDgPoints X W n ≫ Prestack.dgPointsMap f) ≫
        Prestack.dgPoints.algebra Y = wholePartPoints.algebra X W n := fun f => by
    rw [Category.assoc, Category.assoc, Prestack.dgPointsMap_algebra,
      colourPoints.toDgPoints_algebra]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.snd _ _) (pullback.lift_snd _ _ _))
  refine dgPoints_hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((wholeIdentity_dgPointsMap X W _).trans (markedValue_eq_entryValue i).symm)).trans ?_)
    have h : markedValue X W n i ≫ W.proj =
        (pointMark X W n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) ≫ V.proj := by
      rw [markedValue_eq_entryValue, ← Category.assoc (pointMark X W n i), markedPoint_curve]
      simp only [Category.assoc, Prestack.Hom.points_proj]
    refine (LanglandsTheory.markedValue_twist X m τ n ha hω i h).trans
      (Eq.trans ?_ (wholeIdentity_dgPointsMap X W _).symm)
    refine Eq.trans (congrArg (· ≫ m.left) ?_) ((Category.assoc (wholeIdentity X W n)
      (colourPoints.toSpread X W n ≫ Prestack.Hom.points (Prestack.prod.lift
        (Tori.entryValue X W ⟨i⟩) ((spreadProj X W _ ≫ Tori.entryPoint X ⟨i⟩) ≫ τ))) m.left).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ((markedValue_eq_entryValue i).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (wholeIdentity X W n ≫ ·) ?_))
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    · refine (pullback.lift_snd _ _ _).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Prestack.Hom.points τ) (markedPoint_curve X i))).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans (Eq.trans (congrArg (wholeIdentity X W n ≫ ·) ?_)
        (Category.assoc _ _ _).symm))
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (colourPoints.toSpread X W n ≫ ·)
        (pullback.lift_snd _ _ _)) ?_)
      exact (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (halg _)).trans
      (Eq.trans ?_ (halg _).symm))
    simp only [LanglandsTheory.twistPoints, partPoints.map, dgPointsOverMap, pullback.lift_snd_assoc,
      Category.assoc, pullback.lift_snd]

end SatakeTheory

end
