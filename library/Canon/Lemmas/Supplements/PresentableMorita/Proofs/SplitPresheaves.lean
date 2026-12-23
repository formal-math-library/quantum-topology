import Canon.Lemmas.HigherCat.Proofs.MetComponents
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitIdempotents

/-!
# Categories with split idempotents and their presheaves

Whether the algebras of presheaves determine the rigid braided categories in which all idempotents
split, with their equivalences, can be seen on families of algebras of infinity-categories.

## Main results

* `Supplements.IsComponentEquivalence.of_areNaturallyEquivalent`
* `Supplements.exists_presheafObjects_of_isComponentEquivalence`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat HigherFusion

noncomputable section

namespace Supplements

/-- A map that is homotopic to an equivalence onto a union of path components is one too. -/
theorem IsComponentEquivalence.of_areNaturallyEquivalent {X Y : SSet.{u}} {f g : X ⟶ Y}
    (hf : IsComponentEquivalence f) (h : AreNaturallyEquivalent f g) :
    IsComponentEquivalence g := by
  obtain ⟨H, h₀, h₁, -⟩ := h
  exact isComponentEquivalence_iff_toMetComponents.2 (isWeakEquivalence_toMetComponents_of_mk_eq
    (SSet.homotopyClass_mk_eq_of_cylinder H h₀ h₁).symm
      (isComponentEquivalence_iff_toMetComponents.1 hf))

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} (P : PresentableMorita S T)

/-- Presheaves on rigid braided categories form algebras, naturally. These determine the categories
in which all idempotents split if families of algebras do. -/
theorem exists_presheafObjects_of_isComponentEquivalence (hT : IsOpposite T)
    (h : ∀ (F : PresheafFunctor S.proj S.toPrL) (f₀ : nerve RigidBraided ⟶ (InfinityCat.core
        (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) : SSet.{1}))
      (Ψ : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) ⟶
        (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1})),
      AreNaturallyEquivalent (f₀ ▷ _ ≫ algebraFamily _ 2 ≫ CatInftyTimes.product)
        (smallCategories RigidBraided.oppositeCategories) →
      Ψ ≫ (algebraSections _ 2).ι = (algebraSections _ 2).ι ≫ (ihom _).map F.functor →
      IsComponentEquivalence (nerveMap splitIdempotents.ι ≫ f₀ ≫ coreMap Ψ)) :
    ∃ X : PresheafObjects P, IsComponentEquivalence (nerveMap splitIdempotents.ι ≫ X.r) := by
  obtain ⟨F, f₀, Ψ, g, X, hf₀, hΨ, hg, -, hX⟩ := exists_presheafObjects_algebras P hT
  have := hg.2.1
  refine ⟨X, (IsComponentEquivalence.comp_iff (g := g) ?_).1 ?_⟩
  · exact isComponentEquivalence_iff_toMetComponents.2 hg.isWeakEquivalence.toMetComponents
  · rw [Category.assoc]
    exact (h F f₀ Ψ hf₀ hΨ).of_areNaturallyEquivalent (hX.symm.comp_left _)

end Supplements

end
