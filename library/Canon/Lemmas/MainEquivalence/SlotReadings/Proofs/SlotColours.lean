import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.MainEquivalence.SlotReadings.LevelMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourParts

/-!
# The colours of readings of modules

The sheaves at the colours of an operator of Hecke actions with labels are read on local systems
with points.  They are the readings of the colours alone, restricted to the neighbourhoods of the
points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.slotColours`: the colours of an object of the spectral family.
* `SatakeTheory.MainEquivalence.slotLevels`: the readings of all sheaves, and of the colours.
* `SatakeTheory.MainEquivalence.atLevel_slotLevels`: the second are restrictions.
* `SatakeTheory.MainEquivalence.exists_forgetModule`: the natural transformation that forgets the
  module.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding algebraPart)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) (n : ℕ)

variable (X) in
/-- The colours of an object of the spectral family over an operator with labels. -/
def slotColours : pullback (nerveMap (forget.{u + 1} (Fin (n + 1)))) (spectralFamily.proj X W) ⟶
    pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
      (representationFamily.proj X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap colours)
    (pullback.snd _ _ ≫ spectralFamily.keepColours X W) (by
      have h : nerveMap colours.{u + 1} ≫ nerveMap (CommonLabels.forget (Fin (n + 1))) =
        nerveMap (forget.{u + 1} (Fin (n + 1))) ≫ nerveMap algebraPart := rfl
      rw [Category.assoc, h, Category.assoc, spectralFamily.keepColours_proj,
        ← Category.assoc, pullback.condition, Category.assoc])

/-- The readings at both levels. -/
def slotLevels : pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) _ ⋙
      forget.{u + 1} (Fin (n + 1)))) (spectralFamily.proj X W) ⟶
    constantFamily (systemAlgebras X W (n + 1)) (moduleFamilyProj k) :=
  levelReading (colourPositions (Fin (n + 1))) (moduleFamilyProj k) (points x₀ W (n + 1))
    (points_toOperation x₀ W (n + 1)) (points_algebra x₀ W (n + 1))

/-- **The colours are read as the restrictions of their readings** on the neighbourhoods of
tuples. -/
theorem atLevel_slotLevels : atLevel (forget.{u + 1} (Fin (n + 1))) _ _ (moduleFamilyProj k) 1 ≫
    slotLevels x₀ W n = slotColours X W n ≫ readTuples X W n ≫
      constantFamily.pullback (spreadAlgebras X W n) (moduleFamilyProj k)
        (Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)))
          (Prestack.dgPointsMap_algebra _) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows (CommonSlots.{u + 1} (Fin (n + 1))) d.unop.len :=
    (pullback.fst (nerveMap (forget (Fin (n + 1)))) (spectralFamily.proj X W)).app d y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap (forget (Fin (n + 1))))
    (spectralFamily.proj X W)).app _ y = x := ⟨_, rfl⟩
  obtain rfl : σ ⋙ forget (Fin (n + 1)) = τ :=
    (CorrespondenceSimplex.fst_comp (moduleFamilyProj k) y).trans (congrArg Sigma.fst hx)
  let A := atLevel (forget.{u + 1} (Fin (n + 1))) (pullback.fst (localSystemPoints.toAlgebras X W)
    (toAnimated k) ≫ localSystemPoints.toOperation X W) (pullback.snd _ _) (moduleFamilyProj k) 1
  have L₁ : A ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap _ := pullback.lift_fst _ _ _
  have L₂ : A ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have C₁ : slotColours X W n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap colours :=
    pullback.lift_fst _ _ _
  have C₂ : slotColours X W n ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ spectralFamily.keepColours X W := pullback.lift_snd _ _ _
  let F := CategoryTheory.Prod.snd (Fin 2) (CommonSlots.{u + 1} (Fin (n + 1))) ⋙ forget _
  let G : CommonSlots.{u + 1} (Fin (n + 1)) ⥤ Fin 2 × CommonSlots.{u + 1} (Fin (n + 1)) :=
    Prod.sectR 1 _
  have h₁ : (pullback.fst (nerveMap F) (spectralFamily.proj X W)).app d (A.app d y) = σ ⋙ G :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y
  have h₂ : (pullback.snd (nerveMap F) (spectralFamily.proj X W)).app d (A.app d y) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans hx
  have h₃ : (pullback.fst (nerveMap (CommonLabels.forget (Fin (n + 1))))
      (representationFamily.proj X W)).app d ((slotColours X W n).app d y) = σ ⋙ colours :=
    ConcreteCategory.congr_hom (NatTrans.congr_app C₁ d) y
  have h₄ : (pullback.snd (nerveMap (CommonLabels.forget (Fin (n + 1))))
      (representationFamily.proj X W)).app d ((slotColours X W n).app d y) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app C₂ d) y).trans
      (congrArg ((spectralFamily.keepColours X W).app d) hx)
  refine (correspondenceFamily.span_app (Ψ₁ := F) (π₁ := HeckeActionOperad.toFinPtd)
      (colourPositions (Fin (n + 1))).atLevels _ _
      (levelPoints_operation _ _ (points_toOperation x₀ W (n + 1)))
        (levelPoints_base _ _ (points_algebra x₀ W (n + 1))) _ (σ ⋙ G) h₁ s
          h₂).trans (Eq.trans ?_ (congrArg ((constantFamily.pullback (spreadAlgebras X W n)
            (moduleFamilyProj k) (Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)))
              (Prestack.dgPointsMap_algebra _)).app d) (correspondenceFamily.span_app
                (allPositions _) (moduleFamilyProj k) _ _ _ _ (σ ⋙ colours) h₃ _ h₄)).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  refine (congrArg (· ≫ s.1) (levelPart_eq x₀ W n σ)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **The module is forgotten.**  The reading of sheaves over an operator with labels is mapped to
that of its colours, which are restricted to the neighbourhoods of the points. -/
theorem exists_forgetModule [CharZero k] : ∃ ν : mapHo (slotReading x₀ W (n + 1)) ⟶
      mapHo (slotColours X W n ≫ readTuples X W n ≫ constantFamily.pullback (spreadAlgebras X W n)
        (moduleFamilyProj k) (Prestack.dgPointsMap (restrictToTuple X W (Labels.{u} n)))
          (Prestack.dgPointsMap_algebra _)), ∀ x,
    (indexFunctor (constantFamily.proj _ _)).IsStronglyCocartesian
      ((colourPositions (Fin (n + 1))).forgetOthers.app ((indexFunctor (pullback.fst (nerveMap
        (forget.{u + 1} (Fin (n + 1)))) (spectralFamily.proj X W))).obj x)) (ν.app x) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hb : leftFibrations (systemAlgebras X W (n + 1)) := Prestack.leftFibrations_dgPointsAlgebra _
  have hm := (isCoCartesianFamily_moduleFamilyProj k).1
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have := (isSymmetricMonoidal_constantFamily hb hm hpart).isCoCartesianFibration.1
  have := quasicategory_of_innerFibration
    (constantFamily.proj (systemAlgebras X W (n + 1)) (moduleFamilyProj k))
  rw [← atLevel_slotLevels x₀ W n]
  exact exists_forgetOthers (colourPositions (Fin (n + 1))) (points x₀ W (n + 1))
    (points_toOperation x₀ W (n + 1)) (points_algebra x₀ W (n + 1))
    (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
    (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W) hb hm hpart
    (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W).1

end SatakeTheory.MainEquivalence

end
