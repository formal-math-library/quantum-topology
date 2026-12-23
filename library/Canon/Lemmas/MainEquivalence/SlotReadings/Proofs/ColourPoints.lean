import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.RestrictedPoints
import Canon.Lemmas.MainEquivalence.SlotReadings.SlotPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.CommonReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTuples

/-!
# The points of local systems at colours

A local system with a tuple of points has spectral points at the operations with labels in the
tuple.  At the operations whose output is a colour they are its restrictions to the formal
neighbourhood of the tuple.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CommonSlots.colourPositions`: the positions of colours.
* `SatakeTheory.MainEquivalence.points_colour`: the points at colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory.CoarseFunctor LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding algebraPart)
open SatakeTheory.CoarseFunctor.LabelledOperation (labelledPoint labelledPoint_hom_eq)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

namespace CommonSlots

variable (ι : Type)

/-- The positions of the colours among those of an operator. -/
def colourPositions : PositionEmbedding (colours.{u + 1} (ι := ι))
    (forget ι ⋙ HeckeActionOperad.toFinPtd)
    (CommonLabels.forget ι ⋙ FactorisationOperad.toFinPtd) where
  toFun x := algebraEmbedding.toFun x.operator
  strictMono x := algebraEmbedding.strictMono x.operator
  map_eq_some f := algebraEmbedding.map_eq_some f.1

/-- The operations whose output is a colour. -/
def colourOperation : KeptOperation (colourPositions.{u} ι) ⥤
    KeptOperation algebraEmbedding.{u + 1} where
  obj κ := ⟨κ.src.operator, κ.tgt.operator, κ.hom.1, κ.root⟩
  map f := (InfinityCat.Operation.along (forget ι) HeckeActionOperad.toFinPtd).map f
  map_id _ := (InfinityCat.Operation.along (forget ι) HeckeActionOperad.toFinPtd).map_id _
  map_comp _ _ := (InfinityCat.Operation.along (forget ι) HeckeActionOperad.toFinPtd).map_comp _ _

end CommonSlots

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) (n : ℕ)

variable (X) in
/-- The points of a local system with a tuple at the operations whose output is a colour: its
restriction to the neighbourhood of the tuple. -/
def slotColourPoints : nerve (KeptOperation (colourPositions.{u} (Fin (n + 1)))) ⊗
    (Prestack.dgPoints (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
        (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
          representationPoints.toOperation X W) :=
  pullback.lift (fst _ _ ≫ nerveMap (colourOperation (Fin (n + 1))))
    ((nerveMap (KeptOperation.toKept (colourPositions.{u} (Fin (n + 1)))) ⊗ₘ
      Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n))) ≫ commonPoints X W n) (by
    have h : nerveMap (colourOperation.{u} (Fin (n + 1))) ≫
        nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}) =
      nerveMap (KeptOperation.toKept (colourPositions.{u} (Fin (n + 1)))) ≫
        nerveMap (InfinityCat.Operation.along _ FactorisationOperad.toFinPtd) := rfl
    rw [Category.assoc, h]
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (commonPoints_toOperation X W n)).trans (tensorHom_fst_assoc _ _ _))).symm)

/-- These points as restrictions of local systems. -/
theorem slotColourPoints_restrict : slotColourPoints X W n ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
    labelledPoint (fst _ _ ≫ nerveMap (KeptOperation.toKept (colourPositions.{u} (Fin (n + 1))) ⋙
        CommonLabels.toOperation n))
      ((snd _ _ ≫ Prestack.dgPoints.point _) ≫
        Prestack.Hom.points (restrictToTuple X W (Labels.{u} n))) := by
  have h := LabelledOperation.lift_points (fst _ _ ≫ nerveMap (KeptOperation.toKept
      (colourPositions.{u} (Fin (n + 1))) ⋙ CommonLabels.toOperation n))
    (snd (nerve (KeptOperation (colourPositions.{u} (Fin (n + 1))))) _ ≫
      Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)))
  rw [Category.assoc, Prestack.dgPointsMap_point, ← Category.assoc] at h
  refine Eq.trans ?_ h
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  simp only [commonPoints, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerRight_fst, tensorHom_fst_assoc, lift_fst]
    rfl
  · rw [Category.assoc, whiskerRight_snd, tensorHom_snd, lift_snd]

/-- The algebras of the points at colours. -/
theorem points_colour_algebra :
    (nerveMap (KeptOperation.toWhole (colourPositions.{u} (Fin (n + 1)))) ▷ _ ≫
        points x₀ W (n + 1)) ≫ pullback.snd _ _ =
      (slotColourPoints X W n ≫ spectralFamily.colourPoints X W) ≫ pullback.snd _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (points_algebra x₀ W (n + 1))).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
  refine (whiskerRight_snd_assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ pullback.snd _ _) (pullback.lift_snd _ _ _)).symm
  rw [Category.assoc, commonPoints_algebra, tensorHom_snd_assoc, Prestack.dgPointsMap_algebra]

/-- The operations of the points at colours. -/
theorem points_colour_toOperation :
    (nerveMap (KeptOperation.toWhole (colourPositions.{u} (Fin (n + 1)))) ▷ _ ≫
        points x₀ W (n + 1) ≫ pullback.fst _ _) ≫ localSystemPoints.toOperation X W =
      (slotColourPoints X W n ≫ spectralFamily.colourPoints X W ≫ pullback.fst _ _) ≫
        localSystemPoints.toOperation X W := by
  have hl := points_toOperation x₀ W (n + 1)
  have hl' := spectralFamily.colourPoints_toOperation X W
  have hs : slotColourPoints X W n ≫ pullback.fst _ _ =
    fst _ _ ≫ nerveMap (colourOperation _) := pullback.lift_fst _ _ _
  rw [Category.assoc, Category.assoc, hl, Category.assoc, Category.assoc, hl']
  refine (whiskerRight_fst_assoc _ _ _).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ nerveMap (KeptOperation.toWhole algebraEmbedding)) hs)).symm

/-- **The points at colours** are the restrictions to the neighbourhoods of the tuples. -/
theorem points_colour :
    nerveMap (KeptOperation.toWhole (colourPositions.{u} (Fin (n + 1)))) ▷ _ ≫
        points x₀ W (n + 1) =
      slotColourPoints X W n ≫ spectralFamily.colourPoints X W := by
  let K := nerve (KeptOperation (colourPositions.{u} (Fin (n + 1)))) ⊗
    (Prestack.dgPoints (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1})
  let c : K ⟶ nerve (LabelledOperation.{u} n) := fst _ _ ≫ nerveMap
    (KeptOperation.toKept (colourPositions.{u} (Fin (n + 1))) ⋙ CommonLabels.toOperation n)
  let y : K ⟶ (localSystemsWithTuples X W (Labels.{u} n)).points :=
    snd _ _ ≫ Prestack.dgPoints.point _
  let s : K ⟶ labelPoints X W 0 := snd _ _ ≫ startPoints X W (n + 1)
  let z := slotColourPoints X W n ≫ pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.fst _ _) (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hz : z ≫ pullback.snd _ _ =
      labelledPoint c (y ≫ Prestack.Hom.points (restrictToTuple X W (Labels.{u} n))) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (slotColourPoints_restrict W n))
  have hr : z ≫ representationPointsToLocalSystemPoints X W =
      slotColourPoints X W n ≫ spectralFamily.colourPoints X W ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
  have hw := (labelPoints.hasModuleOutput X W 0).comp s
  rw [← Category.assoc] at hw
  -- both are moved from the local system without its tuple
  have h₁ := (isMove_points x₀ W (n := n + 1)).comp
    (nerveMap (KeptOperation.toWhole (colourPositions.{u} (Fin (n + 1)))) ▷ _)
  rw [whiskerRight_snd_assoc, ← Category.assoc (snd _ _)] at h₁
  have h₂ := isMove_labelledPoint hw ((Category.assoc _ _ _).trans ((congrArg (snd _ _ ≫ ·)
    (startPoints_toLocalSystem X W (n + 1)).symm).trans ((Category.assoc _ _ _).symm.trans
      (restrictToCurve_toPoints X s hw rfl).symm))) c hz
  refine pullback.hom_ext ((Category.assoc _ _ _).trans ((h₁.unique h₂ (tuples_ext_of_fst ?_
    fun v hv => ?_)).trans (hr.trans (Category.assoc _ _ _).symm))) (points_colour_algebra x₀ W n)
  · rw [hr]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h := points_colour_toOperation x₀ W n
      simp only [localSystemPoints.toOperation, Category.assoc] at h ⊢
      exact h
    · have h := congrArg (· ≫ toAnimated k) (points_colour_algebra x₀ W n)
      simp only [Category.assoc, ← pullback.condition] at h
      exact h
  · let κ : KeptOperation (colourPositions.{u} (Fin (n + 1))) := nerveEquiv v.1
    obtain ⟨ht, et⟩ := exists_points_app x₀ W (n + 1) ((nerveMap (KeptOperation.toWhole
      (colourPositions.{u} (Fin (n + 1)))) ▷ _).app _ v) rfl
    refine HasTuple.unique ?_ (hasTuple_representationPoints z v) (congrArg Prod.fst hv)
    have hl : ((z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
        LanglandsSpectral.tupleChains X =
          lift c (y ≫ pullback.snd _ _) ≫ LabelledOperation.tupleChains n X := by
      have hp := labelledPoint_hom_eq c _ (restrictToTuple_points_spreadProj y) rfl (n := n)
      rw [hz, hp, Category.assoc]
      exact congrArg (_ ≫ ·) (LabelledOperation.tuples_chains n X)
    have hs := ColourOperation.outputSlot_whole' ((colourOperation (Fin (n + 1))).obj κ)
    have key : ∀ (s s' : HeckeActionOperad.Slot κ.tgt.operator) (_ : s = s') (i : Fin s.labels)
        (i' : Fin s'.labels), i.val = i'.val → κ.tgt.mark s i = κ.tgt.mark s' i' := by
      rintro s _ rfl i i' hi
      rw [Fin.ext hi]
    rw [hl]
    refine et ▸ ⟨rfl, congrArg HeckeActionOperad.Slot.labels hs, fun i i' hi => ?_⟩
    exact heq_of_eq (congrArg (fun j => (nerveEquiv
      ((systemElements W (n + 1)).app _ v.2)).2.down ⟨j⟩) (key _ _ hs i i' hi))

end SatakeTheory.MainEquivalence

end
