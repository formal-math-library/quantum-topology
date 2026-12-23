import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjunction

/-!
# Maps of families embedded in sections

Let two families be embedded in the sections of colours, and let `Φ` be a map between them. It acts
on pairs of an object and labels, it keeps the pullback of modules to new labels, and after `Φ` the
second embedding is given by its values on these pairs.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_restrict`: pullback to new labels is kept.
* `SatakeTheory.CoarseFunctor.comp_map_eq_lift`: the embedding after a map of families.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

open ColourEmbedding

variable {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)

variable (Φ) in
/-- A map of families on pairs of an object and labels. -/
def pairsMap : (matchedPairs q₁ (nerveMap LabelledOperator.proj) : SSet.{w}) ⟶
    matchedPairs q₂ (nerveMap LabelledOperator.proj) :=
  Subcomplex.lift ((matchedPairs _ _).ι ≫ Φ ▷ _) (by
    subst hΦ
    rintro n _ ⟨z, rfl⟩
    exact z.2)

/-- The object and the labels. -/
theorem pairsMap_ι : pairsMap Φ hΦ ≫ (matchedPairs _ _).ι = (matchedPairs _ _).ι ≫ Φ ▷ _ :=
  Subcomplex.lift_ι _ _

variable (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)

/-- Pullback of modules to new labels is kept by maps of families. -/
theorem equivalent_restrict (hq₂ : IsCoCartesianFibration q₂)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e)) :
    AreNaturallyEquivalentOver (pullback.snd q₂ (nerveMap LabelledOperator.relabel))
      (Y₁.restrict ≫ relabelledMap Φ hΦ) (pairsMap Φ hΦ ≫ Y₂.restrict) := by
  have sE := IsPullback.of_hasPullback q₂ (nerveMap LabelledOperator.relabel.{w})
  have h₁ := Y₁.isTransportOf_restrict.comp_over hΦ hc
  have h₂ := Y₂.isTransportOf_restrict.comp_left (pairsMap Φ hΦ)
  rw [reassoc_of% pairsMap_ι hΦ, reassoc_of% pairsMap_ι hΦ, whiskerRight_snd, whiskerRight_fst]
    at h₂
  refine areNaturallyEquivalentOver_of_isPullback sE hq₂ ?_ ?_
  · rw [Category.assoc, relabelledMap, pullback.lift_snd, Y₁.restrict_comp, Category.assoc,
      Y₂.restrict_comp, reassoc_of% pairsMap_ι hΦ, whiskerRight_snd]
  · have := hq₂.1
    have := h₁.equivalent hq₂ h₂ (CatTransfer.areNaturallyEquivalentOver_rfl _)
    simpa only [relabelledMap, Category.assoc, pullback.lift_fst] using this

/-- The values of the map to sections after a map of families. -/
theorem valueMap_comp_snd : (pairsMap Φ hΦ ≫ Y₂.restrict ≫ Y₂.adjoint) ≫
    pullback.snd r (nerveMap LabelledOperator.colours) = (matchedPairs _ _).ι ≫ snd _ _ := by
  have h : Y₂.adjoint ≫ pullback.snd r (nerveMap LabelledOperator.colours) =
    pullback.snd _ _ := Y₂.isOver.2.1
  rw [Category.assoc, Category.assoc, h, Y₂.restrict_comp, reassoc_of% pairsMap_ι hΦ,
    whiskerRight_snd]

/-- The map to sections after a map of families is given by its values. -/
theorem comp_map_eq_lift : Φ ≫ Y₂.map = SectionFamily.lift (σ := q₁)
    (pairsMap Φ hΦ ≫ Y₂.restrict ≫ Y₂.adjoint) (valueMap_comp_snd hΦ Y₂) := by
  refine SectionFamily.hom_ext ?_ fun z y h₁ h₂ => ?_
  · rw [Category.assoc, Y₂.map_proj, hΦ, SectionFamily.lift_proj]
  · rw [SectionFamily.eval_lift _ _ z y h₂ h₂.symm]
    exact Y₂.eval_map _ _ _ _

end SatakeTheory.CoarseFunctor

end
