import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.MainEquivalence.SlotReadings.LevelReading

/-!
# Forgetting positions in readings

The readings of an object at all positions are mapped to those at the positions that are kept, by
forgetting the others.  On homotopy categories this is a natural transformation, whose components
are coCartesian.

## Main definitions and results

* `SatakeTheory.MainEquivalence.changeLevel`: from all positions to those that are kept.
* `SatakeTheory.MainEquivalence.exists_forgetOthers`: the natural transformation.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open InfinityCat.MapEdge (component)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O D O₂ : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} O₂] {Ψ : D ⥤ O}
  {π : O ⥤ FinPtd.{w}} {G : D ⥤ O₂} {π₂ : O₂ ⥤ FinPtd.{w}} (ι : PositionEmbedding G (Ψ ⋙ π) π₂)
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)

variable (D) in
/-- From the first level to the second. -/
def toSecondLevel : Prod.sectR (0 : Fin 2) D ⟶ Prod.sectR (1 : Fin 2) D where
  app X := Prod.mkHom (homOfLE zero_le_one) (𝟙 X)
  naturality _ _ _ := Prod.ext (Subsingleton.elim _ _) ((Category.comp_id _).trans
    (Category.id_comp _).symm)

/-- It keeps the operators. -/
theorem nerveHomotopy_toSecondLevel : nerveHomotopy (toSecondLevel D) ≫
    nerveMap (CategoryTheory.Prod.snd (Fin 2) D) = fst _ _ :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).trans (nerveHomotopy_id (𝟭 D))

variable (Ψ ω β p) in
/-- Objects over the operators, from the first level to the second. -/
def changeLevel : pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) ⊗ Δ[1] ⟶
    pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)) (correspondenceFamily.proj ω β p) :=
  pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ nerveHomotopy (toSecondLevel D))
    (fst _ _ ≫ pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ nerveMap Ψ) nerveHomotopy_toSecondLevel))).trans ?_)
      rw [whiskerRight_fst_assoc, Category.assoc, pullback.condition])

/-- It begins at the first level. -/
theorem ι₀_changeLevel : ι₀ ≫ changeLevel Ψ ω β p = atLevel Ψ ω β p 0 := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [ι₀_fst_assoc]
    exact (pullback.lift_snd _ _ _).symm

/-- It ends at the second level. -/
theorem ι₁_changeLevel : ι₁ ≫ changeLevel Ψ ω β p = atLevel Ψ ω β p 1 := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    rw [ι₁_fst_assoc]
    exact (pullback.lift_snd _ _ _).symm

/-- Objects at the first level are mapped to those at the second by coCartesian edges. -/
theorem isCoCartesianEdge_changeLevel (hp : InnerFibration (correspondenceFamily.proj ω β p))
    (x : (pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p)) _⦋0⦌) :
    IsCoCartesianEdge (pullback.fst (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
        (correspondenceFamily.proj ω β p))
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ changeLevel Ψ ω β p)) := by
  refine .of_isPullback (IsPullback.of_hasPullback _ _).flip ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc]
  have h : changeLevel Ψ ω β p ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  rw [h, component_fst_comp]
  exact isCoCartesianEdge_σ hp _

/-- The operators of these edges. -/
theorem changeLevel_fst (x : (pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p)) _⦋0⦌) :
    (pullback.fst (nerveMap (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ))
        (correspondenceFamily.proj ω β p)).app _
          (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ changeLevel Ψ ω β p)) =
      ComposableArrows.mk₁ ((toSecondLevel D).app (nerveEquiv ((pullback.fst (nerveMap Ψ)
        (correspondenceFamily.proj ω β p)).app _ x))) := by
  have h : changeLevel Ψ ω β p ≫ pullback.fst _ _ =
    pullback.fst _ _ ▷ Δ[1] ≫ nerveHomotopy (toSecondLevel D) := pullback.lift_fst _ _ _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h, lift_whiskerRight_assoc, const_comp]
  have key : ∀ y : (nerve D) _⦋0⦌, SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫
      nerveHomotopy (toSecondLevel D)) =
        ComposableArrows.mk₁ ((toSecondLevel D).app (nerveEquiv y)) := fun y => by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective y
    exact component_nerveHomotopy _ j
  exact key _

variable (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

/-- **The positions that are not kept are forgotten**, naturally. -/
theorem exists_forgetOthers [Quasicategory B] [Quasicategory (constantFamily b p)]
    (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β) (hb : leftFibrations b)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (hq : InnerFibration (correspondenceFamily.proj ω β p)) :
    ∃ ν : mapHo (familyReading p a hω hβ) ⟶
        mapHo (atLevel Ψ ω β p 1 ≫ levelReading ι p a hω hβ), ∀ x,
      (indexFunctor (constantFamily.proj b p)).IsStronglyCocartesian
        (ι.forgetOthers.app ((indexFunctor (pullback.fst (nerveMap Ψ)
          (correspondenceFamily.proj ω β p))).obj x)) (ν.app x) := by
  have h₀ : ι₀ ≫ changeLevel Ψ ω β p ≫ levelReading ι p a hω hβ = familyReading p a hω hβ := by
    rw [← Category.assoc, ι₀_changeLevel, atLevel_zero]
  have h₁ : ι₁ ≫ changeLevel Ψ ω β p ≫ levelReading ι p a hω hβ =
      atLevel Ψ ω β p 1 ≫ levelReading ι p a hω hβ := by
    rw [← Category.assoc, ι₁_changeLevel]
  refine ⟨homotopyHo _ h₀ h₁, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  have e := component_comp (changeLevel Ψ ω β p) (levelReading ι p a hω hβ) x
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (e := component _ h₀ h₁ x) ?_ _ ?_
  · exact (congrArg (IsCoCartesianEdge (constantFamily.proj b p)) e).mpr
      (isCoCartesianEdge_levelReading ι a hω hβ hW hO hb hp hpart
        (isCoCartesianEdge_changeLevel hq x))
  · refine (congrArg ((constantFamily.proj b p).app _) e).trans ?_
    refine (congrArg ((nerveMap ι.levels).app _) (changeLevel_fst x)).trans
      (ComposableArrows.ext₁ rfl rfl ?_)
    have h : ∀ j, ι.levels.map ((toSecondLevel D).app j) = ι.forgetOthers.app j := fun j =>
      (congrArg (ι.forgetOthers.app j ≫ ·) ((G ⋙ π₂).map_id j)).trans (Category.comp_id _)
    exact (h _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end SatakeTheory.MainEquivalence

end
