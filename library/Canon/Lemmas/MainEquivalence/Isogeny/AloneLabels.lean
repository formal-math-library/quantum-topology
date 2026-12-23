import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Colours and modules with new labels alone

Colours with one more for new labels, and modules with these labels, over the module without labels.
A section of colours over the module without labels is a family of such colours.

## Main definitions

* `SatakeTheory.pulledMap`: a map over a base, pulled back.
* `SatakeTheory.aloneColours`, `SatakeTheory.aloneModules`: the colours and the modules.
* `SatakeTheory.IsRestrictedTo`: the pullbacks of modules without labels to all new labels.
* `SatakeTheory.toAloneColours`: the colours of a section.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- A map over a base, pulled back along a map to the base. -/
def pulledMap {E₁ E₂ B T : SSet.{w}} {q₁ : E₁ ⟶ B} {q₂ : E₂ ⟶ B} (g : E₁ ⟶ E₂) (hg : g ≫ q₂ = q₁)
    (t : T ⟶ B) : pullback q₁ t ⟶ pullback q₂ t :=
  pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _)
    (by rw [Category.assoc, hg, pullback.condition])

/-- The sets of new labels. -/
abbrev AloneLabels : Type w :=
  NewLabels.{w} (PlainOperator.moduleObject.{w} 0).size

/-- The colours for new labels alone. -/
abbrev aloneColours {R : SSet.{w}} (r : R ⟶ nerve FactorisationOperad.{w}) : SSet.{w} :=
  pullback r (nerveMap
    (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.colours))

/-- The modules with new labels and without colours. -/
abbrev aloneModules {E : SSet.{w}} (q : E ⟶ nerve PlainOperator.{w}) : SSet.{w} :=
  pullback q (nerveMap
    (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.relabel))

/-- The modules `ρ` with new labels are the pullbacks of the modules `i` without labels. -/
def IsRestrictedTo {E N : SSet.{w}} (q : E ⟶ nerve PlainOperator.{w})
    (i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)))
    (ρ : nerve AloneLabels.{w} ⊗ N ⟶ aloneModules q) : Prop :=
  ρ ≫ pullback.snd _ _ = fst _ _ ∧
    IsTransportOf q (Functor.whiskerLeft (NewLabels.over _) LabelledOperator.toRelabel) (fst _ _)
      (snd _ _ ≫ i ≫ (fibre _ _).ι) (ρ ≫ pullback.fst _ _)

/-- The colours for new labels of the sections over the module without labels. -/
def toAloneColours {R : SSet.{w}} (r : R ⟶ nerve FactorisationOperad.{w}) :
    nerve AloneLabels.{w} ⊗ colourSectionsOver r (PlainOperator.moduleObject 0) ⟶ aloneColours r :=
  pullback.lift (colourSectionValues r _) (fst _ _) (by
    have h := SectionFamily.fibreEval_comp (t := nerveMap LabelledOperator.proj.{w})
      (p := pullback.snd r (nerveMap LabelledOperator.colours))
      (s := nerveEquiv.symm (PlainOperator.moduleObject.{w} 0))
    dsimp only [colourSectionValues, SectionFamily.values]
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, reassoc_of% h]
    simp only [whiskerLeft_snd_assoc, braiding_hom_snd_assoc]
    rfl)

end SatakeTheory

end
