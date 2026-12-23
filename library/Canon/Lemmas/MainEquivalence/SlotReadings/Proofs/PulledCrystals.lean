import Canon.Lemmas.MainEquivalence.Families.PulledReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Pullbacks of sheaves on tuples and their readings

Sheaves on tuples of points pull back to a space over the tuples.  Over colours with n + 1 labels,
the readings of the pullback are the pullbacks of the readings as crystals.  The points of a spread
prestack are such a space.

## Main results

* `SatakeTheory.MainEquivalence.mapObjects_pullback_read`: readings of a pullback.
* `SatakeTheory.MainEquivalence.commonPoints_tuples`: the tuples of the points of a spread prestack.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {D S : Type w} [Category.{0} D] [Category.{0} S] {E E' : SSet.{w}} {p : E ⟶ nerve S}
  {p' : E' ⟶ nerve S} (κ : D ⥤ S) {g : E ⟶ E'} (hg : g ≫ p' = p)

/-- A map of families, on the objects over a category over the operators. -/
abbrev mapObjects : BaseChange κ (indexFunctor p) ⥤ BaseChange κ (indexFunctor p') :=
  BaseChange.lift _ _ (BaseChange.toBase _ _) (BaseChange.toTotal _ _ ⋙ mapHo g) fun f => by
    have h : mapHo g ⋙ indexFunctor p' = indexFunctor p :=
      (SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hg)
    have : (mapHo g ⋙ indexFunctor p').IsHomLift (κ.map f.base) f.total := by
      rw [h]
      exact f.isHomLift
    exact isHomLift_map_of_comp (mapHo g) (indexFunctor p') (κ.map f.base) f.total

/-- Base changes of maps of families, on homotopy categories. -/
theorem mapObjects_comp_baseChangeHo (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') : mapObjects κ hg ⋙ baseChangeHo κ hp' =
      baseChangeHo κ hp ⋙ mapHo (pullback.lift (pullback.fst (nerveMap κ) p)
        (pullback.snd _ _ ≫ g) (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·)
          hg.symm).trans (Category.assoc _ _ _).symm))) := by
  refine comp_baseChangeHo κ hp' ?_ ?_
  · refine Eq.trans ?_ (congrArg (baseChangeHo κ hp ⋙ ·)
      ((SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor
        (pullback.lift_fst _ _ _)))).symm
    exact (baseChangeHo_comp_index κ hp).symm
  · refine Eq.trans ?_ (congrArg (baseChangeHo κ hp ⋙ ·) ((mapHo_comp _ _).symm.trans
      ((congrArg mapHo (pullback.lift_snd _ _ _)).trans (mapHo_comp _ _)))).symm
    exact congrArg (· ⋙ mapHo g) (baseChangeHo_comp_mapHo κ hp).symm

end

variable {k : Type u} [Field k] [CharZero k]

section

variable {X : Over (Spec (CommRingCat.of k))} {n : ℕ} {Z K : SSet.{u + 1}}
  (t : Z ⟶ (operationTuples X).left) {ω : Z ⟶ nerve FactorisationOperation.{u + 1}}
  {a : Z ⟶ animatedAlgebras k} (hω : t ≫ operationTuples.toOperation X = ω)
  (ha : t ≫ operationTuples.toAlgebras X = a) {b : K ⟶ DGAlgebra k}
  {z : nerve (InfinityCat.Operation (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙
    FactorisationOperad.toFinPtd)) ⊗ K ⟶ pullback a (toAnimated k)}
  (hz : z ≫ pullback.fst _ _ ≫ ω =
    fst _ _ ≫ nerveMap (InfinityCat.Operation.along _ FactorisationOperad.toFinPtd))
  (hzb : z ≫ pullback.snd _ _ = snd _ _ ≫ b)
  (f : K ⟶ (Prestack.dgPoints (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}))
  (hf : f ≫ Prestack.dgPoints.algebra _ = b)

/-- **Pulled back to a space over the tuples**, sheaves on tuples are read as the pullbacks of their
readings. -/
theorem mapObjects_pullback_read (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    (h : z ≫ dgPointsOverMap t ha = _ ◁ f ≫ crystalPoints X n) :
    mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) (sheafFamily.pullback_proj t hω ha) ⋙
        baseChangeHo _ hq ⋙ mapHo (familyReading (moduleFamilyProj k) z hz hzb) =
      crystalReading X n ⋙ mapHo (constantFamily.pullback (Prestack.dgPoints.algebra _)
        (moduleFamilyProj k) f hf) := by
  refine (congrArg (· ⋙ mapHo (familyReading (moduleFamilyProj k) z hz hzb))
    (mapObjects_comp_baseChangeHo _ (sheafFamily.pullback_proj t hω ha)
      (isCoCartesianFibration_tupleFamily X) hq)).trans ?_
  have e := congrArg mapHo (pullback_familyReading_square (p := moduleFamilyProj k) hz hzb
    (crystalPoints_toOperation X n) (crystalPoints_algebra X n) (dgPointsOverMap t ha)
    (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, hω]) (pullback.lift_snd _ _ _)
      f hf h)
  exact congrArg (baseChangeHo _ (isCoCartesianFibration_tupleFamily X) ⋙ ·)
    ((mapHo_comp _ _).symm.trans (e.trans (mapHo_comp _ _)))

end

section

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

omit [CharZero k] in
/-- The tuples of the points of a spread prestack. -/
theorem commonPoints_tuples :
    commonPoints X W n ≫ dgPointsOverMap (representationPoints X W).hom rfl =
      _ ◁ Prestack.dgPointsMap (spreadProj X W (Labels.{u} n)) ≫ crystalPoints X n := by
  refine pullback.hom_ext ?_ ?_
  · have h₁ : commonPoints X W n ≫ pullback.fst _ _ ≫ (representationPoints X W).hom =
        (nerveMap (CommonLabels.toOperation n) ⊗ₘ (Prestack.dgPoints.point _ ≫
          Prestack.Hom.points (spreadProj X W (Labels.{u} n)))) ≫ LabelledOperation.tuples n X := by
      have h := LabelledOperation.lift_points (X := X) (W := W) (n := n)
        (fst _ _ ≫ nerveMap (CommonLabels.toOperation n)) (snd _ _)
      have h' : lift (fst _ _ ≫ nerveMap (CommonLabels.toOperation n)) (snd _ _) =
          nerveMap (CommonLabels.toOperation n) ▷
            (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      rw [h'] at h
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (representationPoints X W).hom)
        ((Category.assoc _ _ _).trans h)).trans
          ((LabelledOperation.labelledPoint_hom _ _).trans ?_))
      refine congrArg (· ≫ LabelledOperation.tuples n X) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (lift_fst _ _).trans (tensorHom_fst _ _).symm
      · exact (lift_snd _ _).trans ((Category.assoc _ _ _).trans (tensorHom_snd _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (h₁.trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ LabelledOperation.tuples n X) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp [Prestack.dgPointsMap_point]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((commonPoints_algebra X W n).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (crystalPoints_algebra X n))).symm)))
    exact ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
      (Prestack.dgPointsMap_algebra _))).symm

end

end SatakeTheory.MainEquivalence
