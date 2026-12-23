import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.MainEquivalence.DegreeParts.SpreadsMap

/-!
# Local systems near the subsets of a family

A `W`-local system on `X` has restrictions to neighbourhoods of the finite subsets of a family.
They are kept by the restriction of a family to smaller subsets.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.familyEvaluation X W A`: restriction to the subsets of `A`.
* `MainEquivalence.familyEvaluation_map`: it is natural in the family.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral FurtherNotions SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Restriction of local systems to the neighbourhoods of the subsets of a family. -/
def familyEvaluation (A : SubsetFamily X) :
    Prestack.prod (localSystems X W) ((functorDeRham k).obj A.index) ⟶ (spreads X W).obj A :=
  spreadOver.lift (Prestack.prod.lift (Prestack.prod.fst _ _)
      (Prestack.prod.snd _ _ ≫ familyMap X A.subset) ≫ ranEvaluation X W)
    (Prestack.prod.snd _ _) (by rw [Category.assoc, ranEvaluation_proj, Prestack.prod.lift_snd])

theorem familyEvaluation_toRan (A : SubsetFamily X) :
    familyEvaluation X W A ≫ spreadOver.toRan X W _ = Prestack.prod.lift (Prestack.prod.fst _ _)
      (Prestack.prod.snd _ _ ≫ familyMap X A.subset) ≫ ranEvaluation X W :=
  spreadOver.lift_toRan _ _ _

theorem familyEvaluation_toBase (A : SubsetFamily X) :
    familyEvaluation X W A ≫ spreadOver.toBase X W _ = Prestack.prod.snd _ _ :=
  spreadOver.lift_toBase _ _ _

variable {X} in
/-- **Restriction to smaller subsets keeps evaluation.** -/
theorem familyEvaluation_map {A B : SubsetFamily X} (φ : A ⟶ B) :
    familyEvaluation X W A ≫ (spreads X W).map φ =
      Prestack.prod.map (𝟙 _) ((functorDeRham k).map φ.index) ≫ familyEvaluation X W B := by
  refine spreadOver.hom_ext ?_ ?_
  · have h := ranEvaluation_spreadRestrict X W (φ.index ≫ B.subset) A.subset φ.subset_le
      (Prestack.prod.fst (localSystems X W) ((functorDeRham k).obj A.index)) (Prestack.prod.snd _ _)
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (h.trans ?_))))
    refine congrArg Prestack.Hom.points (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (familyEvaluation_toRan X W B))).symm)
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Prestack.prod.lift_fst, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Category.comp_id]
    · rw [Prestack.prod.lift_snd, Category.assoc, Prestack.prod.lift_snd, ← Category.assoc,
        Prestack.prod.map_snd, Category.assoc]
      exact congrArg (_ ≫ ·) ((functorDeRham k).map_comp φ.index B.subset)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (spreadOver.shrink_toBase W φ.index φ.subset_le)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (familyEvaluation_toBase X W A)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (familyEvaluation_toBase X W B))).symm
    exact (Prestack.prod.map_snd _ _).symm

end MainEquivalence
