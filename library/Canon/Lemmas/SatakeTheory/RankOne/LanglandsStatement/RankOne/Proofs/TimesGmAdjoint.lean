import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.ReachedAdjoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmAtlas

/-!
# The comonadic adjunction of the atlas `W ⟶ W × B𝔾ₘ`

Pullback of D-modules along the atlas has a right adjoint when the D-modules on `W × B𝔾ₘ` are
presentable, and every D-module there is the limit, preserved by pullback, of cofree ones.  So
the D-modules on `W × B𝔾ₘ` are the side over the D-modules on `W` in the comparison of comonadic
adjunctions.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5.

## Main results

* `LanglandsStatement.RankOne.exists_comonadicAdjunction_schemeToTimesGm`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SSet Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] (W : Over (Spec (CommRingCat.of k)))

/-- **Pullback of D-modules from `W × B𝔾ₘ` to `W` is the left adjoint of a comonadic adjunction**,
the D-modules on `W × B𝔾ₘ` being presentable. -/
theorem exists_comonadicAdjunction_schemeToTimesGm
    [hX₀ : Quasicategory (Prestack.QCoh (schemeTimesGm W).deRham : SSet.{u + 1})]
    [hZ₀ : Quasicategory (Prestack.QCoh (schemePrestack W).deRham : SSet.{u + 1})]
    (hX : InfinityCat.IsPresentable.{u} (Prestack.QCoh (schemeTimesGm W).deRham : SSet.{u + 1}))
    (hZ : HasSmallFillers.{u} (Prestack.QCoh (schemePrestack W).deRham : SSet.{u + 1})) :
    IsConservative (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) ∧
      ∃ g' : (⟨_, hZ₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩,
        Nonempty (Bicategory.Adjunction (a := (⟨_, hX₀⟩ : SSet.QCat.{u + 1})) (b := ⟨_, hZ₀⟩)
          (ObjectProperty.homMk (ClassicalPrestack.dmodPullback (schemeToTimesGm W))) g') ∧
        ∀ y : (Prestack.QCoh (schemeTimesGm W).deRham : SSet.{u + 1}) _⦋0⦌,
          ∃ (K : SSet.{u + 1})
            (c : K ⊗ Δ[1] ⟶ (Prestack.QCoh (schemeTimesGm W).deRham : SSet.{u + 1}).op),
            InfinityCat.IsColimitCocone c (opObjEquiv.symm y) ∧
            InfinityCat.IsColimitCocone
              (c ≫ opFunctor.map (ClassicalPrestack.dmodPullback (schemeToTimesGm W)))
              (opObjEquiv.symm
                ((ClassicalPrestack.dmodPullback (schemeToTimesGm W)).app _ y)) ∧
            ∀ i : K _⦋0⦌, ∃ z, opObjEquiv ((ι₀ ≫ c).app _ i) = g'.hom.app _ z :=
  ClassicalPrestack.exists_comonadicAdjunction_dmodPullback _
    (fun x _ => exists_smooth_reach_schemeToTimesGm W x) hX hZ

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
