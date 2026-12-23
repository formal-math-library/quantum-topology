import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions

/-!
# Colours act on modules with labels

In a family over the operators with modules, in which the objects over colours and modules are
pairs, every colour acts on the modules with given labels.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isColourAction`: colours act.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R} {Q : NewLabels.{w} 0}
  {C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌} {n k : ℕ}

/-- Colours act on the modules with given labels. -/
theorem exists_isColourAction (hq : IsCoCartesianFibration q) (hr : InnerFibration r)
    (hc : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (h : ∀ X : PlainOperator.{w}, ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
      fibre q (nerveEquiv.symm (PlainOperator.moduleObject X.size)),
        IsAssociatedFunctor q (nerve.edgeMk X.toModule) F ∧
          InfinityCat.IsEquivalence (lift (colourMap hc _) F))
    (f : (⟨colour.obj Q, n⟩ : PlainOperator.{w}) ⟶ PlainOperator.moduleObject k) :
    ∃ a, IsColourAction q col C f a := by
  have := hq.1
  have := quasicategory_fibre q (nerveEquiv.symm (PlainOperator.moduleObject.{w} n))
  have := quasicategory_fibre r (nerveEquiv.symm (colour.{w}.obj Q))
  obtain ⟨F, hF, -, -, G, -, hG⟩ := h ⟨colour.obj Q, n⟩
  let g := lift (SSet.const C) (𝟙 (modulesOver q n)) ≫ G
  have hg := hG.comp_left (lift (SSet.const C) (𝟙 (modulesOver q n)))
  rw [← Category.assoc, Category.comp_id] at hg
  obtain ⟨a, ha⟩ := exists_carries hq f g
  refine ⟨a, g, ?_, ?_, ha⟩
  · have h₂ := hg.comp_right (snd _ _)
    rw [Category.assoc, lift_snd, lift_snd] at h₂
    exact (carries_comp hF g).of_target h₂
  · have h₁ := hg.comp_right (fst _ _)
    rw [Category.assoc, lift_fst, lift_fst] at h₁
    exact (congrArg₂ (AreNaturallyEquivalentOver r) ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (colourMap_ι hc _))) (SSet.const_comp _ _)).mp h₁.comp_fibre_ι

end SatakeTheory.CoarseFunctor

end
