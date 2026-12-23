import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Scalars.MoveHomotopy

/-!
# Sheaves pulled back to spectral points without change of operation

The spectral points move over their own tuples: their maps lose the change of operation.  Pulling
sheaves back along this is naturally equivalent to doing nothing.

## Main definitions and results

* `SatakeTheory.selfMove`: the spectral points moved over their tuples.
* `SatakeTheory.areNaturallyEquivalentOver_selfMove`: pullback of sheaves along it.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.SpectralFibration (CountsAt isDiscreteLeftFibration_heckeTuples)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

theorem exists_selfMove : ∃ T : (localSystemPoints X W).left ⟶ (localSystemPoints X W).left,
    T ≫ (localSystemPoints X W).hom = (localSystemPoints X W).hom ∧ IsMove (𝟙 _) T :=
  exists_isMove (𝟙 _) _ (Category.id_comp _) fun v => by
    rw [Category.id_comp]
    exact ⟨rfl, id, fun h => Or.inr ⟨h, fun i => ⟨i, HEq.rfl⟩⟩⟩

/-- The spectral points moved over their tuples. -/
def selfMove : (localSystemPoints X W).left ⟶ (localSystemPoints X W).left :=
  (exists_selfMove X W).choose

theorem selfMove_hom : selfMove X W ≫ (localSystemPoints X W).hom = (localSystemPoints X W).hom :=
  (exists_selfMove X W).choose_spec.1

theorem isMove_selfMove : IsMove (𝟙 _) (selfMove X W) :=
  (exists_selfMove X W).choose_spec.2

/-- The same with dg algebras. -/
def selfMoveDG : pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift (pullback.fst _ _ ≫ selfMove X W) (pullback.snd _ _) (by
    rw [Category.assoc, localSystemPoints.toAlgebras, reassoc_of% selfMove_hom]
    exact pullback.condition)

theorem selfMoveDG_toOperation :
    selfMoveDG X W ≫ pullback.fst _ _ ≫ localSystemPoints.toOperation X W =
      pullback.fst _ _ ≫ localSystemPoints.toOperation X W := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [localSystemPoints.toOperation, reassoc_of% selfMove_hom]

theorem selfMoveDG_snd : selfMoveDG X W ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- **Pulling sheaves back to spectral points without change of operation does nothing**, up to
natural equivalence over the operators. -/
theorem areNaturallyEquivalentOver_selfMove [Algebra ℚ k] :
    AreNaturallyEquivalentOver (spectralFamily.proj X W)
      (correspondenceFamily.pullback (moduleFamilyProj k) (selfMoveDG X W)
        (selfMoveDG_toOperation X W) (selfMoveDG_snd X W)) (𝟙 _) := by
  have := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve HeckeOperation.{u}) (animatedAlgebras k)
  have hT := (isDiscreteLeftFibration_heckeTuples (X := X)).leftFibrations
  have := SSet.leftFibrations.innerFibration hT
  have : Quasicategory (heckeTuples X).left :=
    quasicategory_of_innerFibration (heckeTuples X).hom
  have hL : leftFibrations (localSystemPoints X W).hom :=
    mappingFibration.leftFibrations_hom
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom
        (heckeTuples.toAlgebras X) W.property)
  have : SSet.InnerFibration (correspondenceFamily.proj
      (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)) :=
    (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  obtain ⟨h, h₀, h₁, hh⟩ := (isMove_selfMove X W).exists_homotopy
    ((selfMove_hom X W).trans (Category.id_comp _).symm)
  rw [Category.id_comp] at hh
  obtain ⟨J, C, j₀, j₁, ε, hε, hC, C₀, C₁⟩ := LanglandsTheory.exists_cylinder hL h _ hh
  let a := localSystemPoints.toAlgebras X W
  let ω := localSystemPoints.toOperation X W
  let D := pullback a (toAnimated k)
  have hCa : C ≫ a = fst _ _ ≫ a :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ heckeTuples.toAlgebras X) hC).trans
      (Category.assoc _ _ _))
  have hCω : C ≫ ω = fst _ _ ≫ ω :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) hC).trans (Category.assoc _ _ _))
  let hd : D ⊗ J ⟶ D := pullback.lift (pullback.fst a (toAnimated k) ▷ J ≫ C)
    (fst _ _ ≫ pullback.snd _ _)
    (by rw [Category.assoc, hCa, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hdω : hd ≫ pullback.fst a (toAnimated k) ≫ ω = fst _ _ ≫ pullback.fst _ _ ≫ ω :=
    (pullback.lift_fst_assoc _ _ _ _).trans
      (by rw [Category.assoc, hCω, whiskerRight_fst_assoc])
  have hdβ : hd ≫ pullback.snd a (toAnimated k) = fst _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hdj : ∀ (j : J _⦋0⦌) (c : (localSystemPoints X W).left ⟶ (localSystemPoints X W).left)
      (hc : lift (𝟙 _) (SSet.const j) ≫ C = c) (G : D ⟶ D),
      G ≫ pullback.fst a (toAnimated k) = pullback.fst _ _ ≫ c →
      G ≫ pullback.snd a (toAnimated k) = pullback.snd _ _ →
      lift (𝟙 D) (SSet.const j) ≫ hd = G := by
    intro j c hc G h₁ h₂
    refine pullback.hom_ext ?_ ?_
    · rw [h₁, Category.assoc, pullback.lift_fst, ← hc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ C) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp [SSet.comp_const]
    · rw [h₂, Category.assoc, hdβ, lift_fst_assoc, Category.id_comp]
  have e := LanglandsTheory.areNaturallyEquivalentOver_pullback (moduleFamilyProj k) hd hdω hdβ ε hε
    (g₀ := selfMoveDG X W) (g₁ := 𝟙 D)
    (hdj j₀ _ (C₀.trans h₀) _ (pullback.lift_fst _ _ _) (selfMoveDG_snd X W))
    (hdj j₁ _ (C₁.trans h₁) _ ((Category.id_comp _).trans (Category.comp_id _).symm)
      (Category.id_comp _))
    (selfMoveDG_toOperation X W) (selfMoveDG_snd X W) (Category.id_comp _) (Category.id_comp _)
  rw [LanglandsTheory.correspondencePullback_id] at e
  exact e

end SatakeTheory
