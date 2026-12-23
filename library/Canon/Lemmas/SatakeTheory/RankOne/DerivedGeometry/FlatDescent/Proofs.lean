import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence

/-!
# Flat descent for modules

Modules over semifree algebras descend along Čech conerves of faithfully flat maps.

## Main results

* `DerivedGeometry.modules_satisfy_flatDescent_proved`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat Opposite

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- **Flat descent for modules.** -/
theorem modules_satisfy_flatDescent_proved (k : Type u) [Field k] [CharZero k] :
    InfinityCat.IsEquivalence (toAnimated k) ∧
    ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      (∃ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X ∧
          X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R) ∧
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          let q := moduleFamilyProj k
          let g := X ▷ NFin.{u + 1}
          let ι := nerveMap ((AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up) :
            AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} AugmentedSimplexCategory)
          IsSymmetricMonoidal (coCartesianSectionsProj q g) ∧
          IsSymmetricMonoidal (coCartesianSectionsProj q (ι ▷ NFin.{u + 1} ≫ g)) ∧
          IsSymMonFunctor (coCartesianSectionsProj q g)
            (coCartesianSectionsProj q (ι ▷ NFin.{u + 1} ≫ g))
            (coCartesianSectionsRestrict q g ι) ∧
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict q g ι) ∧
          ∃ e : (coCartesianSections q g : SSet.{u + 1}) ⟶ DerivedGeometry.Mod (algebraVertex R),
            e ≫ (DerivedGeometry.Mod (algebraVertex R)).ι = coCartesianSectionsEval q g
                (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) ∧
              IsSymMonFunctor (coCartesianSectionsProj q g) (modProj (algebraVertex R)) e ∧
              InfinityCat.IsEquivalence e :=
  ⟨isEquivalence_toAnimated k, fun _ _ φ hφ =>
    ⟨exists_conerve φ, fun _ hX hR => sections_clauses_of_conerve hX hφ hR⟩⟩

end SatakeTheory.RankOne.DerivedGeometry
