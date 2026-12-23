import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Equivalence
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RetractDescent

/-!
# Representations over one Hecke colour are sheaves on a spread prestack

The points over the identity of a Hecke colour with `n + 1` labels in one cluster are tuples of
`n + 1` points of the curve with a map to `W` out of all the arrows out of the tuple, also those
that change the operation.  Restriction to the arrows that keep the operation is a deformation
retraction onto the points of the prestack `W` spread over the power.  So the quasi-coherent
sheaves on this prestack are the fibre of the family of representations over the colour.

## Main definitions and results

* `SatakeTheory.colourPoints`, `SatakeTheory.colourPoints.toDgPoints`: the points over the identity and
  their map to the dg points of the spread prestack.
* `SatakeTheory.colourPoints.descends_toDgPoints`: sections descend along it.
* `SatakeTheory.fromSpreadSheaves`, `SatakeTheory.isEquivalence_fromSpreadSheaves`: the sheaves on the
  spread prestack are the fibre over the colour.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples AlgebraicGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The points over the identity of a Hecke colour with one cluster, with their dg algebras. -/
abbrev colourPoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (wholeOperation n)) :
      Δ[0] ⟶ nerve FactorisationOperation.{u + 1})
    (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W)

namespace colourPoints

/-- Such a point as a point of the spaces over the operations. -/
abbrev toPoints : colourPoints X W n ⟶ (representationPoints X W).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- Its dg algebra. -/
abbrev toDGAlgebra : colourPoints X W n ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The dg algebra presents the algebra. -/
theorem toPoints_toAlgebras :
    toPoints X W n ≫ representationPoints.toAlgebras X W = toDGAlgebra X W n ≫ toAnimated k :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.condition
    (f := representationPoints.toAlgebras X W) (g := toAnimated k))).trans
      (Category.assoc _ _ _).symm)

/-- Its tuple lies over the identity of the colour. -/
theorem toPoints_hom :
    (toPoints X W n ≫ (representationPoints X W).hom) ≫ (operationTuples X).hom =
      (toDGAlgebra X W n ≫ toAnimated k) ≫ atWholeChains n := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ ((SSet.comp_const _ _).symm.trans
      ((congrArg (_ ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm))
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (pullback.condition.symm.trans (SSet.comp_const _ _))))
  · refine Eq.trans ?_ ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm))
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (toPoints_toAlgebras X W n))

/-- The tuple of points of the curve of such a point. -/
def toTuples : colourPoints X W n ⟶ (tuplesDeRham X (Labels n)).points :=
  (isPullback_powerSection X n).lift (toPoints X W n ≫ (representationPoints X W).hom)
    (toDGAlgebra X W n ≫ toAnimated k) (toPoints_hom X W n)

/-- It is the tuple of the point. -/
theorem toTuples_powerSection :
    toTuples X W n ≫ powerSection X n = toPoints X W n ≫ (representationPoints X W).hom :=
  (isPullback_powerSection X n).lift_fst _ _ _

/-- It lies over the algebra of the point. -/
theorem toTuples_proj :
    toTuples X W n ≫ (tuplesDeRham X (Labels n)).proj = toDGAlgebra X W n ≫ toAnimated k :=
  (isPullback_powerSection X n).lift_snd _ _ _

/-- Such a point over the tuples of the power. -/
def toPower : colourPoints X W n ⟶ pullback (representationPoints X W).hom (powerSection X n) :=
  pullback.lift (toPoints X W n) (toTuples X W n) (toTuples_powerSection X W n).symm

/-- Such a point as a point of the prestack spread over the power. -/
def toSpread : colourPoints X W n ⟶ (spreadPrestack X W (Labels n)).points :=
  toPower X W n ≫ (spreadRestriction X W n).left

/-- It keeps the algebra. -/
theorem toSpread_proj :
    toSpread X W n ≫ (spreadPrestack X W (Labels n)).proj = toDGAlgebra X W n ≫ toAnimated k := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (toPower X W n ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (tuplesDeRham X (Labels n)).proj) (Over.w (spreadRestriction X W n))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
    (toTuples_proj X W n))

/-- The tuples of the power lie over the identity of the colour. -/
theorem powerSection_toOperation :
    powerSection X n ≫ (operationTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm (wholeOperation n)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (isPullback_powerSection X n).w).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (SSet.comp_const _ _))))

/-- **The points of the power with their dg algebras are those of the colour.** -/
theorem isPullback_toPower :
    IsPullback (toPower X W n) (toDGAlgebra X W n)
      (pullback.snd (representationPoints X W).hom (powerSection X n) ≫
        (tuplesDeRham X (Labels n)).proj) (toAnimated k) := by
  refine IsPullback.mk' ?_ (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (toTuples_proj X W n))
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ ?_)
    · have h := h₁ =≫ pullback.fst _ _
      rw [Category.assoc, Category.assoc, toPower, pullback.lift_fst] at h
      exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  · have hp : a ≫ pullback.fst _ _ ≫ (representationPoints X W).hom =
        a ≫ pullback.snd _ _ ≫ powerSection X n :=
      congrArg (a ≫ ·) pullback.condition
    have ha : (a ≫ pullback.fst _ _) ≫ representationPoints.toAlgebras X W = b ≫ toAnimated k := by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ w)
      refine (congrArg (a ≫ ·) (Category.assoc _ _ _).symm).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Category.assoc _ _ _))).trans ?_
      exact congrArg (fun t => a ≫ pullback.snd _ _ ≫ t) (powerSection_toAlgebras X n)
    have ho : pullback.lift (a ≫ pullback.fst _ _) b ha ≫ pullback.fst _ _ ≫
        representationPoints.toOperation X W = SSet.const (nerveEquiv.symm (wholeOperation n)) := by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Category.assoc _ _ _).symm)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Category.assoc _ _ _))).trans ?_
      refine (congrArg (fun t => a ≫ pullback.snd _ _ ≫ t) (powerSection_toOperation X n)).trans ?_
      exact (congrArg (a ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
    let z : C ⟶ colourPoints X W n := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from C) _
      ((SSet.comp_const _ _).trans ho.symm)
    have hz : z ≫ pullback.snd _ _ = pullback.lift (a ≫ pullback.fst _ _) b ha :=
      pullback.lift_snd _ _ _
    have hz₁ : z ≫ toPoints X W n = a ≫ pullback.fst _ _ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (pullback.lift_fst _ _ _))
    have hz₂ : z ≫ toDGAlgebra X W n = b :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (pullback.lift_snd _ _ _))
    refine ⟨z, pullback.hom_ext ?_ ((isPullback_powerSection X n).hom_ext ?_ ?_), hz₂⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans hz₁)
    · refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (pullback.lift_snd _ _ _)).trans (toTuples_powerSection X W n)))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₁).trans
        ((Category.assoc _ _ _).trans (hp.trans (Category.assoc _ _ _).symm)))
    · refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (z ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans (toTuples_proj X W n)))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans
        (w.symm.trans (Category.assoc _ _ _).symm))

/-- Such a point as a dg point of the prestack spread over the power. -/
def toDgPoints :
    colourPoints X W n ⟶ (Prestack.dgPoints (spreadPrestack X W (Labels n)) : SSet.{u + 1}) :=
  (Prestack.isPullback_dgPoints _).lift (toSpread X W n) (toDGAlgebra X W n) (toSpread_proj X W n)

/-- It keeps the point. -/
theorem toDgPoints_point :
    toDgPoints X W n ≫ (Prestack.dgPoints (spreadPrestack X W (Labels n))).ι ≫ fst _ _ =
      toSpread X W n :=
  (Prestack.isPullback_dgPoints _).lift_fst _ _ _

/-- It keeps the dg algebra. -/
theorem toDgPoints_algebra :
    toDgPoints X W n ≫ Prestack.dgPoints.algebra (spreadPrestack X W (Labels n)) =
      toDGAlgebra X W n :=
  (Prestack.isPullback_dgPoints _).lift_snd _ _ _

/-- **Sections descend along the map to the dg points of the spread prestack.** -/
theorem descends_toDgPoints {S Y : SSet.{u + 1}} [Quasicategory S] {q : Y ⟶ S}
    (hq : InnerFibration q) (w : DGAlgebra k ⟶ S) :
    MarkedPair.Descends q (Prestack.dgPoints.algebra (spreadPrestack X W (Labels n)) ≫ w)
      (toDgPoints X W n) := by
  refine descends_of_isPullback hq (isPullback_toPower X W n) (Prestack.isPullback_dgPoints _)
    (r := (spreadRestriction X W n).left) (s := (spreadExtension X W n).left) ?_
    (congrArg CommaMorphism.left (spreadExtension_restriction X W n))
    (lift (snd _ _) (fst _ _) ≫ (spreadHomotopy X W n).left) ?_ ?_ ?_
    (toDgPoints_point X W n) (toDgPoints_algebra X W n) w
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (tuplesDeRham X (Labels n)).proj) (Over.w (spreadExtension X W n)))
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (snd _ _) (fst _ _) ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesDeRham X (Labels n)).proj)
        (Over.w (spreadHomotopy X W n))).trans (Category.assoc _ _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)).trans (spreadHomotopy_start X W n))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)).trans (spreadHomotopy_end X W n))

end colourPoints

variable [CharZero k]

/-- **Sheaves on the spread prestack in the fibre of representations over a Hecke colour**: a sheaf
gives at a point over the identity of the colour its module at the map out of the neighbourhoods of
the points of the tuple. -/
def fromSpreadSheaves :
    (Prestack.QCoh (spreadPrestack X W (Labels n)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm (wholeObj.{u} n)) :=
  correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := wholeObj.{u} n) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _
    (moduleFamilyProj k) (Prestack.dgPoints.algebra (spreadPrestack X W (Labels n)))
    (colourPoints.toDgPoints X W n) (colourPoints.toDgPoints_algebra X W n)

/-- **Sheaves on the spread prestack are the fibre of representations over the Hecke colour.** -/
theorem isEquivalence_fromSpreadSheaves : IsEquivalence (fromSpreadSheaves X W n) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (LanglandsSpectral.tupleFibre
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)
      (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k))
      (moduleFamilyProj k) (ComposableArrows.mk₀ (wholeObj.{u} n))) :=
    quasicategory_fibre (representationFamily.proj X W) (nerveEquiv.symm (wholeObj.{u} n))
  have h := colourPoints.descends_toDgPoints X W n (isCoCartesianFamily_moduleFamilyProj k).1.1
    (lift (𝟙 _) (SSet.const (NFin.pt 1)))
  rw [comp_lift, Category.comp_id, SSet.comp_const] at h
  exact LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := wholeObj.{u} n) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _ _ _ _
    (colourPoints.toDgPoints_algebra X W n) (isCoCartesianFamily_moduleFamilyProj k).1 h

end SatakeTheory

end
