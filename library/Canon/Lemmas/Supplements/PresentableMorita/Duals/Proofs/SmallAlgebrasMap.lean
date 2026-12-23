import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointedObjectsMap
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PresheafPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallPoints
import Canon.Lemmas.PointedMorita.Proofs.LeftFibration

/-!
# Algebras of pointed small infinity-categories give algebras with points

Presheaves carry the composite algebras of pointed small infinity-categories to composite algebras
of presentable infinity-categories with points, which are representable.

## Main results

* `Supplements.isComposite_comp_pointedFamilies`
* `Supplements.exists_smallAlgebrasMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace InfinityCat

/-- The maps between powers that composites give. -/
theorem deltaPowerPush_trans {V V' V'' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}}
    {q'' : V'' ⟶ NFin.{u}} {F : V ⟶ V'} {G : V' ⟶ V''} (hF : F ≫ q' = q) (hG : G ≫ q'' = q')
    (hFG : (F ≫ G) ≫ q'' = q) (cF : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
    (cG : ∀ e, IsCoCartesianEdge q' e → IsCoCartesianEdge q'' (G.app _ e))
    (cFG : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q'' ((F ≫ G).app _ e)) (n : ℕ)
    (k : SegalGamma) :
    deltaPowerPush hF cF n k ≫ deltaPowerPush hG cG n k = deltaPowerPush hFG cFG n k := by
  rw [← cancel_mono (deltaPower q'' n k).ι, Category.assoc, deltaPowerPush_ι, deltaPowerPush_ι,
    deltaPowerPush_ι_assoc, ← comp_whiskerRight, ← Functor.map_comp]

end InfinityCat

namespace Supplements

variable {n : ℕ}

/-- Edges of pointed families are coCartesian if they are so without the points. -/
theorem isCoCartesianEdge_pointedFamilies_iff (e : pointedFamilies _⦋1⦌) :
    IsCoCartesianEdge (pointedFamiliesProj ≫ CatInftyTimes.proj) e ↔
      IsCoCartesianEdge CatInftyTimes.proj (pointedFamiliesProj.app _ e) :=
  ⟨isCoCartesianEdge_app_of_leftFibrations CatInftyTimes.isCoCartesianFibration_proj
    (leftFibrations_leftPart _) e,
    fun he => ((leftFibrations_leftPart _).isCoCartesianEdge e).comp he⟩

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)

/-- Presheaves as a symmetric monoidal functor of pointed small infinity-categories. -/
theorem pointedFamilies_functor_proj :
    (pointedFamiliesProj ≫ F.functor) ≫ S.proj = pointedFamiliesProj ≫ CatInftyTimes.proj := by
  rw [Category.assoc, F.functor_proj]

/-- It keeps coCartesian edges. -/
theorem isCoCartesianEdge_pointedFamilies_functor (e : pointedFamilies _⦋1⦌)
    (he : IsCoCartesianEdge (pointedFamiliesProj ≫ CatInftyTimes.proj) e) :
    IsCoCartesianEdge S.proj ((pointedFamiliesProj ≫ F.functor).app _ e) :=
  F.isCoCartesianEdge _ ((isCoCartesianEdge_pointedFamilies_iff e).1 he)

/-- **Presheaves keep composite algebras** of pointed small infinity-categories. -/
theorem isComposite_comp_pointedFamilies (hn : 1 ≤ n) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (M : NDelta.over.{1} I ⟶
      (deltaPower (pointedFamiliesProj ≫ CatInftyTimes.proj) n k : SSet.{1}))
    (hM : DeltaAlg.IsComposite
      (deltaPower.proj (pointedFamiliesProj ≫ CatInftyTimes.proj) n k) I M) :
    DeltaAlg.IsComposite (deltaPower.proj S.proj n k) I
      (M ≫ deltaPowerPush (pointedFamilies_functor_proj F)
        (isCoCartesianEdge_pointedFamilies_functor F) n k) := by
  have hg (D : SSet.{1}) (r : D ⟶ NDelta.{1} 1)
      (hr : IsDeltaOfSymmetric CatInftyTimes.proj.{0} r) :=
    hasGoodRelativeTensorProducts_catInftyTimes hr
  have h := ((DeltaAlg.isComposite_comp_deltaPowerPush_iff rfl (leftFibrations_leftPart _)
    isCoCartesianEdge_pointedFamilies_iff isSymmetricMonoidal_pointedFamilies
    (inferInstance : InfinityCat.IsSymmetricMonoidal CatInftyTimes.proj.{0})
    (fun _ _ hr => hasGoodRelativeTensorProducts_pointedFamilies hr) hg hn).2
      hM).comp_presheafPowers F S.isSymmetricMonoidal S.isEquivalence S.comp_proj hg hn
  rw [Category.assoc, deltaPowerPush_trans] at h
  exact h

/-- **The algebras of pointed small infinity-categories** map to those of presentable ones with
points, by presheaves and representable presheaves. -/
theorem exists_smallAlgebrasMap {T : CatInfty.{1} ⟶ CatInfty.{1}} (hn : 1 ≤ n)
    (P : PointedMorita S.proj (S.pointsProj T) n) {J : pointedFamilies ⟶ S.points T}
    (hJ : J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor)
    (hJc : ∀ e, IsCoCartesianEdge (S.pointsProj T) (J.app _ e))
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)} {ι : Y ⟶ gammaAmbient pointedFamilies n}
    (hι : IsAlgGammaEmbedding (pointedFamiliesProj ≫ CatInftyTimes.proj) ι) :
    ∃ Φ : Y ⟶ P.pointed, Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J n :=
  P.exists_pointedObjectsMap hJ hJc (pointedFamilies_functor_proj F)
    (isCoCartesianEdge_pointedFamilies_functor F) (isComposite_comp_pointedFamilies F hn) hι

end Supplements

end
