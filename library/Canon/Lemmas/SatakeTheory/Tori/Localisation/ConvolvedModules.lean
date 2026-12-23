import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# A further colour acting on a module with labels

A colour beside a module with labels acts on it.  When the module becomes a colour, the colour is
convolved with it.

## Main definitions

* `SatakeTheory.NewLabels.convolveModule`: this operation, for all labels at once.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.NewLabels

/-- Maps to one colour with another name of it. -/
lemma comp_eqToHom_colour {P : FactorisationOperad.{w}} {c c' : Fin 1 → FactorisationColour.{w}}
    (hc : c = c') (F : P ⟶ (⟨FinPtd.of 1, c⟩ : FactorisationOperad.{w})) :
    (∀ a, FactorisationOperad.Hom.index
      (F ≫ eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1)) hc)) a =
        FactorisationOperad.Hom.index F a) ∧
    ∀ a b h h' i, (FactorisationOperad.Hom.label
      (F ≫ eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1)) hc)) a b h i).val =
        (FactorisationOperad.Hom.label F a b h' i).val := by
  subst hc
  rw [eqToHom_refl, Category.comp_id]
  exact ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- The convolution of two colours is the action of the second on the first as a module. -/
lemma convolveNew_app (Z : NewLabels.{w} 0 × NewLabels.{w} 0) :
    (∀ a, FactorisationOperad.Hom.index (convolveNew.app Z) a =
      WithModule.index (actSecondMap.{w} Z.1.card Z.2.card) a) ∧
    ∀ {a b} h h' i, FactorisationOperad.Hom.label (convolveNew.app Z) a b h i =
      WithModule.label (actSecondMap Z.1.card Z.2.card) a b h' i := by
  have h₁ : convolveNew.app Z = (convolveMap Z.1.card Z.2.card).points ≫
      eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1))
        (cons_whole (Z.1.card + Z.2.card + 1) _)).symm := congrArg (_ ≫ ·) (eqToHom_app _ _)
  obtain ⟨hi, hl⟩ := comp_eqToHom_colour (cons_whole.{w} (Z.1.card + Z.2.card + 1) Fin.elim0).symm
    (convolveMap Z.1.card Z.2.card).points
  refine ⟨fun (a : Fin 2) => ?_, @fun (a : Fin 2) (b : Fin 1) h h' i => ?_⟩
  · rw [h₁]
    refine (hi a).trans ?_
    match a with
    | 0 => rfl
    | 1 => rfl
  · obtain rfl := Subsingleton.elim (0 : Fin 1) b
    have key : ∀ {P Q : FactorisationOperad.{w}} {F F' : P ⟶ Q} (_ : F = F') {a b}
        (h : FactorisationOperad.Hom.index F a = some b)
        (h' : FactorisationOperad.Hom.index F' a = some b) i,
        FactorisationOperad.Hom.label F a b h i = FactorisationOperad.Hom.label F' a b h' i := by
      rintro P Q F _ rfl a b h h' i
      rfl
    refine Fin.ext ((congrArg Fin.val (key h₁ h ((hi a).trans rfl) i)).trans
      ((hl a (0 : Fin 1) _ rfl i).trans ?_))
    match a with
    | 0 => rfl
    | 1 => rfl

/-- **A colour beside a module acts on it**, and is convolved with it when the module is a
colour. -/
def convolveModule : besideColour.{w} ⋙ LabelledOperator.toModuleColours ⟶
    (union ⋙ over (PlainOperator.moduleObject 0)) ⋙ LabelledOperator.toModuleColours where
  app Z := (⟨actSecondMap Z.1.card Z.2.card, convolveNew.app Z, (convolveNew_app Z).1,
    (convolveNew_app Z).2⟩ : ModuleColours.Hom ⟨(colour.obj Z.2), Z.1.card⟩
      ⟨(PlainOperator.moduleObject 0).points, Z.1.card + Z.2.card + 1⟩)
  naturality _ _ f := ModuleColours.Hom.ext (actBeside.naturality f) (convolveNew.naturality f)

end SatakeTheory.NewLabels

end
