import Canon.Lemmas.MainEquivalence.Families.Proofs.SelectedPositions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LevelSelections

/-!
# Families read at two levels

The sections of a family on correspondences are read at the points of one space, at all positions of
an operator or at some of them.  The readings at both levels are natural in the operators and in the
space, and the map from the first level to the second selects positions.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readLevels`: the readings of a family at both levels.
* `SatakeTheory.MainEquivalence.isStronglyCocartesian_nextLevel`: the map between the levels selects.
* `SatakeTheory.MainEquivalence.moveBase_readLevels`: the readings are natural.
-/

universe w

open CategoryTheory Limits SSet SatakeTheory.CoarseFunctor InfinityCat MonoidalCategory Simplicial
  CartesianMonoidalCategory Opposite LanglandsSpectral LanglandsTheory.Sections
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {O D D' O₂ O₂' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D']
  [Category.{0} O₂] [Category.{0} O₂'] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}} {G : D ⥤ O₂}
  {π₂ : O₂ ⥤ FinPtd.{w}} (ι : PositionEmbedding G (Ψ ⋙ π) π₂) (F : D' ⥤ D) {G' : D' ⥤ O₂'}
  {π₂' : O₂' ⥤ FinPtd.{w}} (ι' : PositionEmbedding G' ((F ⋙ Ψ) ⋙ π) π₂') {B E W Z Z' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W} {a' : nerve (Operation ((F ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
  (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (F ⋙ Ψ) π)) (hβ' : a' ≫ β = snd _ _ ≫ b')

/-- **Readings at both levels are natural** in the operators and in the space. -/
theorem levelReading_square (hl : (𝟭 (Fin 2)).prod F ⋙ ι.levels = ι'.levels)
    (hι : ∀ X, HEq (ι.toFun (F.obj X)) (ι'.toFun X)) (g : Z ⟶ Z') (hg : g ≫ b' = b)
    (h : nerveMap (Operation.along F (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a') :
    pullback.lift (pullback.fst (nerveMap (CategoryTheory.Prod.snd (Fin 2) D' ⋙ F ⋙ Ψ))
          (correspondenceFamily.proj ω β p) ≫ nerveMap ((𝟭 (Fin 2)).prod F)) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫ levelReading ι p a hω hβ =
      levelReading ι' p a' hω' hβ' ≫ constantFamily.pullback b' p g hg := by
  rw [levelReading_eq_positionReading, levelReading_eq_positionReading]
  have hF : nerveMap (Operation.along ((𝟭 (Fin 2)).prod F) ((CategoryTheory.Prod.snd (Fin 2) D ⋙
      Ψ) ⋙ π)) ▷ Z ≫ bothPoints a = _ ◁ g ≫ bothPoints a' := by
    have h' := congrArg (nerveMap (Operation.along (CategoryTheory.Prod.snd (Fin 2) D')
      ((F ⋙ Ψ) ⋙ π)) ▷ Z ≫ ·) h
    refine Eq.trans ?_ (h'.trans ?_)
    · rfl
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a')
        (MonoidalCategory.whisker_exchange _ _).symm).trans (Category.assoc _ _ _))
  have sq := positionReading_square (p := p) (Ψ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)
    ι.atLevels (bothPoints_operation _ hω) (bothPoints_base _ hβ) ((𝟭 (Fin 2)).prod F)
    (bothPoints_operation _ hω') (bothPoints_base _ hβ') g hg hF
  have h' : ∀ x, HEq ((ι.atLevels.along ((𝟭 (Fin 2)).prod F)).toFun x) (ι'.atLevels.toFun x) := by
    rintro ⟨i, x⟩
    match i with
    | 0 => rfl
    | 1 => exact hι x
  have e := positionReading_congr (p := p) (Ψ := CategoryTheory.Prod.snd (Fin 2) D' ⋙ F ⋙ Ψ)
    (ι.atLevels.along ((𝟭 (Fin 2)).prod F)) (bothPoints_operation _ hω') (bothPoints_base _ hβ')
    ι'.atLevels hl h'
  exact sq.trans (congrArg (· ≫ _) e)

end

section

variable {O D D' O₂ O₂' : Type w} [Category.{0} O] [Category.{0} D] [Category.{0} D']
  [Category.{0} O₂] [Category.{0} O₂'] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}} {G : D ⥤ O₂}
  {π₂ : O₂ ⥤ FinPtd.{w}} (ι : PositionEmbedding G (Ψ ⋙ π) π₂) {B E W Z Z' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
  {A : SSet.{w}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  {m : A ⟶ correspondenceFamily ω β p} (hm : m ≫ correspondenceFamily.proj ω β p = α)

/-- Objects over operators, mapped to the sections on correspondences. -/
def ontoSections (κ : D ⥤ O) : pullback (nerveMap κ) α ⟶
    pullback (nerveMap κ) (correspondenceFamily.proj ω β p) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ m)
    (pullback.condition.trans ((congrArg (_ ≫ ·) hm.symm).trans (Category.assoc _ _ _).symm))

/-- Readings at moved objects. -/
theorem moveBase_ontoSections {κ : D ⥤ O} {F : D' ⥤ D} {T T' : SSet.{w}}
    {R : pullback (nerveMap κ) (correspondenceFamily.proj ω β p) ⟶ T}
    {R' : pullback (nerveMap (F ⋙ κ)) (correspondenceFamily.proj ω β p) ⟶ T'} {t : T' ⟶ T}
    (h : pullback.lift (pullback.fst _ _ ≫ nerveMap F) (pullback.snd (nerveMap (F ⋙ κ))
      (correspondenceFamily.proj ω β p)) ((Category.assoc _ _ _).trans pullback.condition) ≫ R =
        R' ≫ t) :
    moveBase (indexFunctor α) F rfl ⋙ baseChangeHo κ hα ⋙ mapHo (ontoSections hm κ ≫ R) =
      (baseChangeHo (F ⋙ κ) hα ⋙ mapHo (ontoSections hm (F ⋙ κ) ≫ R')) ⋙ mapHo t := by
  refine moveBase_reading hα rfl ((Category.assoc _ _ _).symm.trans (((congrArg (· ≫ R) ?_).trans
    (Category.assoc _ _ _)).trans ((congrArg (ontoSections hm _ ≫ ·) h).trans
      (Category.assoc _ _ _).symm)))
  refine pullback.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd_assoc _ _ _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

/-- **The readings of a family at both levels**, on homotopy categories. -/
def readLevels : BaseChange (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) (indexFunctor α) ⥤
    ((truncation 2).obj (constantFamily b p)).HomotopyCategory :=
  baseChangeHo _ hα ⋙ mapHo (ontoSections hm _ ≫ levelReading ι p a hω hβ)

theorem ontoSections_levelReading_proj :
    (ontoSections hm (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) ≫ levelReading ι p a hω hβ) ≫
      constantFamily.proj b p = pullback.fst _ _ ≫ nerveMap ι.levels :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (correspondenceFamily.span_proj _ _ _ _ _)).trans
    (pullback.lift_fst_assoc _ _ _ _))

theorem readLevels_comp : readLevels ι hω hβ hα hm ⋙ homotopyIndex (constantFamily.proj b p) =
    BaseChange.toBase _ _ ⋙ ι.levels := by
  refine (congrArg (baseChangeHo _ hα ⋙ ·) (mapHo_comp_indexFunctor _ _)).trans ?_
  refine (congrArg (fun f => baseChangeHo _ hα ⋙ indexFunctor f)
    (ontoSections_levelReading_proj ι hω hβ hm)).trans ?_
  refine (congrArg (baseChangeHo _ hα ⋙ ·) (indexFunctor_comp_nerveMap ι.levels
    (pullback.fst _ _))).trans ?_
  exact congrArg (· ⋙ ι.levels) (baseChangeHo_comp_index _ _)

/-- **Readings select**: the map from all positions to those that are kept. -/
theorem isStronglyCocartesian_nextLevel [Quasicategory B] (hb : leftFibrations b)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (x : BaseChange Ψ (indexFunctor α)) :
    (homotopyIndex (constantFamily.proj b p)).IsStronglyCocartesian
      (ι.levels.map ((toSecondLevel D).app x.base))
        ((readLevels ι hω hβ hα hm).map ((nextLevel Ψ (indexFunctor α)).app x)) := by
  have hS := (isSymmetricMonoidal_constantFamily hb hp hpart).1
  have := hS.1
  have := quasicategory_of_innerFibration (constantFamily.proj b p)
  refine isStronglyCocartesian_baseChangeHo (κ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)
    (κ' := ι.levels) (q := constantFamily.proj b p) hα
      (g := ontoSections hm _ ≫ levelReading ι p a hω hβ)
        (ontoSections_levelReading_proj ι hω hβ hm) (fun e v he => ?_) _ _ _ _
  have h : ontoSections hm (CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ m := pullback.lift_snd _ _ _
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, he, σ_naturality_apply] at h₁
  exact isCoCartesianEdge_span_degenerate (Ψ₁ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ) (π₁ := π)
    ι.atLevels (leftFibrations_constantOperations hb)
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp
      hpart (levelPoints ι a) (levelPoints_operation ι a hω) (levelPoints_base ι a hβ)
        (e := (ontoSections hm _).app _ e) h₁

/-- The first level. -/
theorem levelBase_zero_readLevels : levelBase Ψ (indexFunctor α) 0 ⋙ readLevels ι hω hβ hα hm =
    baseChangeHo _ hα ⋙ mapHo (ontoSections hm _ ≫ familyReading p a hω hβ) := by
  refine (moveBase_ontoSections hα hm (κ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)
    (F := Prod.sectR 0 D) (R := levelReading ι p a hω hβ) (R' := familyReading p a hω hβ)
      (t := 𝟙 _) ((atLevel_zero ι a hω hβ).trans (Category.comp_id _).symm)).trans ?_
  exact congrArg (baseChangeHo _ hα ⋙ ·)
    ((mapHo_comp _ _).symm.trans (congrArg mapHo (Category.comp_id _)))

/-- **The readings at both levels are natural** in the operators and in the space. -/
theorem moveBase_readLevels (F : D' ⥤ D) {G' : D' ⥤ O₂'} {π₂' : O₂' ⥤ FinPtd.{w}}
    (ι' : PositionEmbedding G' ((F ⋙ Ψ) ⋙ π) π₂') {b' : Z' ⟶ B}
    {a' : nerve (Operation ((F ⋙ Ψ) ⋙ π)) ⊗ Z' ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (F ⋙ Ψ) π)) (hβ' : a' ≫ β = snd _ _ ≫ b')
    (hl : (𝟭 (Fin 2)).prod F ⋙ ι.levels = ι'.levels)
    (hι : ∀ X, HEq (ι.toFun (F.obj X)) (ι'.toFun X)) (g : Z ⟶ Z') (hg : g ≫ b' = b)
    (h : nerveMap (Operation.along F (Ψ ⋙ π)) ▷ Z ≫ a = _ ◁ g ≫ a') :
    moveBase (indexFunctor α) ((𝟭 (Fin 2)).prod F) rfl ⋙ readLevels ι hω hβ hα hm =
      readLevels (Ψ := F ⋙ Ψ) ι' hω' hβ' hα hm ⋙ mapHo (constantFamily.pullback b' p g hg) :=
  moveBase_ontoSections hα hm (κ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)
    (F := (𝟭 (Fin 2)).prod F) (levelReading_square ι F ι' hω hβ hω' hβ' hl hι g hg h)

end

end SatakeTheory.MainEquivalence
