import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.PathFibreProduct.UnitFibreSplit
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.ColourComap

/-!
# The spectral points over a colour operation are the representation points

At an operation with a colour of the factorisation operad as output the spectral points are the
points of representations, up to equivalence over the dg algebras.

## Main results

* `SatakeTheory.isEquivalenceOver_keptPointsAt_colourPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsStatement.HeckeActionOperad (algebraEmbedding)
open LanglandsSpectral (operationPoints)
open LanglandsTheory (keptPointsAt toKeptPoints keptPointsAt_base)

noncomputable section

namespace SatakeTheory

section

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {A D M : SSet.{u + 1}}

/-- The points over an operation and over algebras of another kind form a base change. -/
theorem isPullback_operationPoints (ω : M ⟶ nerve (Operation π)) (β : M ⟶ A) (a : D ⟶ A)
    (ρ : Operation π) :
    IsPullback (pullback.snd _ _ ≫ pullback.fst β a)
      (operationPoints.base (pullback.fst β a ≫ ω) (pullback.snd β a) ρ) (lift ω β)
      (lift (SSet.const (nerveEquiv.symm ρ)) a) := by
  have hc : ∀ {K : SSet.{u + 1}} (s : K ⟶ M) (t : K ⟶ D) (h : s ≫ lift ω β = t ≫ lift
      (SSet.const (nerveEquiv.symm ρ)) a), s ≫ β = t ≫ a ∧
        (stdSimplex.isTerminalObj₀.from K : K ⟶ Δ[0]) ≫ SSet.const (nerveEquiv.symm ρ) = s ≫ ω := by
    intro K s t h
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    exact ⟨h₂, (SSet.comp_const _ _).trans (h₁.trans (SSet.comp_const _ _)).symm⟩
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift
    (stdSimplex.isTerminalObj₀.from _) (pullback.lift s.fst s.snd (hc _ _ s.condition).1)
      ((hc _ _ s.condition).2.trans ?_)) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst]
      exact pullback.condition.symm.trans
        ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd, pullback.condition]
      exact (Category.assoc _ _ _).symm
  · exact (pullback.lift_fst_assoc _ _ _ _).symm
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  · refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ ?_)
    · rw [pullback.lift_snd, pullback.lift_fst, Category.assoc, h₁]
    · rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, h₂]

end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The spaces of maps out of the points that count at colours. -/
abbrev colourMaps : Over (colourTuples X).left :=
  mappingFibration (colourSupport X) ((Over.pullback (colourTuples.toOperationTuples X)).obj
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj))

/-- They are the spectral points over the tuples at colours. -/
theorem isPullback_colourMaps :
    IsPullback (mappingFibration.pushBase (colourTuples.isDiscreteLeftFibration_toHecke X)
        (heckeSupportToColourSupport X) (colourTarget X W)).left (colourMaps X W).hom
      (localSystemPoints X W).hom (colourTuples.toHecke X) := by
  refine mappingFibration.isPullback_pushBase _ _ _ ?_
  have h := (IsPullback.of_hasPullback
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj).hom
    (colourTuples.toOperationTuples X)).paste_horiz
      (IsPullback.of_hasPullback W.obj.hom (operationTuples.toAlgebras X))
  rw [(colourTuples.toOperationTuples_toAlgebras X).trans
    (colourTuples.toHecke_toAlgebras X).symm] at h
  refine IsPullback.of_right (h₁₂ := pullback.fst W.obj.hom (heckeTuples.toAlgebras X))
    (v₁₃ := W.obj.hom) (h₂₂ := heckeTuples.toAlgebras X) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
  exact Eq.mpr (congrArg (IsPullback · _ _ _) (pullback.lift_fst _ _ _)) h

/-- **At a colour the spectral points are the representation points**, up to equivalence over the
dg algebras. -/
theorem isEquivalenceOver_keptPointsAt_colourPoints (κ : ColourOperation.{u + 1}) :
    IsEquivalenceOver
      (operationPoints.base _ (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k)) _)
      (operationPoints.base _ (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) _)
      (keptPointsAt algebraEmbedding (spectralFamily.colourPoints X W)
        (spectralFamily.colourPoints_toOperation X W) κ) := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve ColourOperation.{u + 1}) (animatedAlgebras k)
  let C := colourTuples X
  let M := representationPoints X W
  let s := colourTuples.toOperationTuples X
  let E := (mappingFibration.comap s (colourSupportToOperationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left
  let f : DGAlgebra k ⟶ nerve ColourOperation.{u + 1} ⊗ animatedAlgebras k :=
    lift (SSet.const (nerveEquiv.symm κ)) (toAnimated k)
  -- the representation points as a base change
  have sq₁ := (IsPullback.of_hasPullback M.hom s).paste_vert
    (isPullback_colourTuples_toOperationTuples X)
  have hX₀ := isPullback_operationPoints (representationPoints.toOperation X W)
    (representationPoints.toAlgebras X W) (toAnimated k) ((KeptOperation.toKept _).obj κ)
  have sq₂ := (isPullback_colourMaps X W).paste_vert (isPullback_colourTuples_toHecke X)
  have hY₀ := isPullback_operationPoints (localSystemPoints.toOperation X W)
    (localSystemPoints.toAlgebras X W) (toAnimated k) ((KeptOperation.toWhole _).obj κ)
  have e₁ : lift (representationPoints.toOperation X W) (representationPoints.toAlgebras X W) =
      M.hom ≫ (operationTuples X).hom :=
    CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
      ((lift_snd _ _).trans (Category.assoc _ _ _).symm)
  have e₂ : lift (localSystemPoints.toOperation X W) (localSystemPoints.toAlgebras X W) =
      (localSystemPoints X W).hom ≫ (heckeTuples X).hom :=
    CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
      ((lift_snd _ _).trans (Category.assoc _ _ _).symm)
  have f₁ : lift (SSet.const (nerveEquiv.symm ((KeptOperation.toKept _).obj κ))) (toAnimated k) =
      f ≫ colourBaseToFactorisation := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans ?_) ((lift_snd _ _).trans ?_)
    · refine Eq.trans ?_ ((congrArg (f ≫ ·) colourBaseToFactorisation_fst).symm.trans
        (Category.assoc _ _ _).symm)
      exact ((lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl)))).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) colourBaseToFactorisation_snd).trans
        (lift_snd _ _))).symm
  have f₂ : lift (SSet.const (nerveEquiv.symm ((KeptOperation.toWhole _).obj κ))) (toAnimated k) =
      f ≫ colourBaseToHecke := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans ?_) ((lift_snd _ _).trans ?_)
    · refine Eq.trans ?_ ((congrArg (f ≫ ·) colourBaseToHecke_fst).symm.trans
        (Category.assoc _ _ _).symm)
      exact ((lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl)))).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) colourBaseToHecke_snd).trans
        (lift_snd _ _))).symm
  rw [e₁, f₁] at hX₀
  rw [e₂, f₂] at hY₀
  have hX := IsPullback.of_right' hX₀ sq₁
  have hY := IsPullback.of_right' hY₀ sq₂
  have hM : leftFibrations (((Over.pullback s).obj M).hom ≫ C.hom) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq₁
      (e₁ ▸ LanglandsSpectral.leftFibrations_representationPoints X W)
  have hN : leftFibrations ((colourMaps X W).hom ≫ C.hom) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq₂
      (e₂ ▸ LanglandsTheory.SpectralFibration.leftFibrations_localSystemPoints X W)
  have hE := isEquivalenceOver_comap_colourSupport X W
  obtain ⟨e, he, he'⟩ := (hE.compBase hM hN).exists_baseChange hM.isCoCartesianFibration
    hN.isCoCartesianFibration hX hY
  -- a representation point with its tuple at the colour
  let L : pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) ⟶ ((Over.pullback s).obj M).left :=
    pullback.lift (pullback.snd _ _) (keptPointTuple X W)
      (keptPointTuple_toOperationTuples X W).symm
  let T : operationPoints (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W) ((KeptOperation.toKept algebraEmbedding).obj κ) ⟶
        pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
          (representationPoints.toOperation X W) :=
    toKeptPoints algebraEmbedding κ ≫ pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ pullback.fst _ _) (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hL : T ≫ L = sq₁.lift _ _ (hX₀.w.trans (Category.assoc _ _ _).symm) := by
    refine sq₁.hom_ext ?_ ?_
    · refine Eq.trans ?_ (sq₁.lift_fst _ _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (T ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (toKeptPoints algebraEmbedding κ ≫ ·)
        (pullback.lift_snd _ _ _)).trans ?_)
      exact pullback.lift_snd_assoc _ _ _ _
    · refine Eq.trans ?_ (sq₁.lift_snd _ _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (T ≫ ·)
        ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _))).trans ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (T ≫ ·) (lift_fst _ _)).trans ?_)
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm
        refine (Category.assoc _ _ _).trans ((congrArg (toKeptPoints algebraEmbedding κ ≫ ·)
          (pullback.lift_fst _ _ _)).trans ((pullback.lift_fst _ _ _).trans ?_))
        exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (T ≫ ·) (lift_snd _ _)).trans ?_)
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm
        refine (Category.assoc _ _ _).trans ((congrArg (toKeptPoints algebraEmbedding κ ≫ ·)
          ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) pullback.condition)))).trans ?_)
        exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _).symm
  have key : keptPointsAt algebraEmbedding (spectralFamily.colourPoints X W)
        (spectralFamily.colourPoints_toOperation X W) κ = e := by
    have hp := keptPointsAt_base algebraEmbedding (spectralFamily.colourPoints X W)
      (spectralFamily.colourPoints_toOperation X W) (β := pullback.snd _ _)
      (β' := pullback.snd _ _) (pullback.lift_snd _ _ _) κ
    refine hY.hom_ext ((sq₂.hom_ext ?_ ?_).trans he.symm) (hp.trans he'.1.symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq₂.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ (congrArg (fun l => (l ≫ E) ≫ _) hL)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
        (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (toKeptPoints algebraEmbedding κ ≫ ·)
        (pullback.lift_fst _ _ _)).trans ?_)
      simp only [T, L, Category.assoc, representationPointsToLocalSystemPoints_eq]
      rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq₂.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hp).trans (hX.w.symm.trans ?_))
      exact (congrArg (_ ≫ ·) ((congrArg (· ≫ C.hom) hE.1).symm.trans (Category.assoc _ _ _))).trans
        (Category.assoc _ _ _).symm
  rw [key]
  exact he'

end SatakeTheory

end
