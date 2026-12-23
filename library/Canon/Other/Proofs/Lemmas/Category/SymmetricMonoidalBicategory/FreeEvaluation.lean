import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# Evaluation of a presented symmetric monoidal bicategory in a model

A model of a presentation `P` gives a symmetric monoidal homomorphism from `P.Free` whose
comparisons of tensor products and units are identities.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData SymmetricMonoidalHomomorphism

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] (I : P.Model M)

/-- Evaluation in a model is a pseudofunctor that respects composition strictly. -/
abbrev evalPseudofunctor : Pseudofunctor P.Free M where
  obj a := I.evalObj a.word
  map f := I.evalHom f
  map₂ η := evalCell I η
  map₂_id _ := rfl
  map₂_comp η θ := Quotient.inductionOn₂ η θ fun _ _ => rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ η := by
    induction η using Quotient.inductionOn with | _ η => ?_
    change I.evalHom f ◁ I.toInterpretation.eval₂ η =
      𝟙 _ ≫ (I.evalHom f ◁ I.toInterpretation.eval₂ η) ≫ 𝟙 _
    simp
  map₂_whisker_right η h := by
    induction η using Quotient.inductionOn with | _ η => ?_
    change I.toInterpretation.eval₂ η ▷ I.evalHom h =
      𝟙 _ ≫ (I.toInterpretation.eval₂ η ▷ I.evalHom h) ≫ 𝟙 _
    simp
  map₂_associator f g h := by
    change (α_ (I.evalHom f) (I.evalHom g) (I.evalHom h)).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫
      (α_ (I.evalHom f) (I.evalHom g) (I.evalHom h)).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ (I.evalHom f)).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ (I.evalHom f)).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ (I.evalHom f)).hom = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ (I.evalHom f)).hom
    simp

set_option maxHeartbeats 800000 in
-- The laws are checked against those of the identity by unfolding the evaluation.
/-- The data of evaluation as a homomorphism: all comparisons are identities. -/
abbrev evalData : SymmetricMonoidalHomomorphismData P.Free M where
  toPseudofunctor := evalPseudofunctor I
  tensorComparison _ _ := Bicategory.Equivalence.id _
  tensorComparisonNat f g := BicatSquare.id (tensorHom (I.evalHom f) (I.evalHom g))
  unitComparison := Bicategory.Equivalence.id _
  associativityCell a b c :=
    idAssociativityCell (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  leftUnitCell a := idLeftUnitCell (I.evalObj a.word)
  rightUnitCell a := idRightUnitCell (I.evalObj a.word)
  braidingCell _ _ := λ_ _ ≪≫ (ρ_ _).symm
  tensorComparisonNat_natural := by
    rintro a a' b b' f f₁ g g₁ ⟨η⟩ ⟨θ⟩
    exact (idData M).tensorComparisonNat_natural
      (I.toInterpretation.eval₂ η) (I.toInterpretation.eval₂ θ)
  tensorComparisonNat_id a b :=
    (idData M).tensorComparisonNat_id (I.evalObj a.word) (I.evalObj b.word)
  tensorComparisonNat_comp f f' g g' :=
    (idData M).tensorComparisonNat_comp (I.evalHom f) (I.evalHom f') (I.evalHom g) (I.evalHom g')
  associativityCell_natural f g h :=
    (idData M).associativityCell_natural (I.evalHom f) (I.evalHom g) (I.evalHom h)
  leftUnitCell_natural f := (idData M).leftUnitCell_natural (I.evalHom f)
  rightUnitCell_natural f := (idData M).rightUnitCell_natural (I.evalHom f)
  braidingCell_natural f g := (idData M).braidingCell_natural (I.evalHom f) (I.evalHom g)

set_option maxHeartbeats 2000000 in
-- Unfolding the value of a long pasting needs more than the default.
/-- The homomorphism from the bicategory presented by `P` to a model of `P`: evaluation, with
identity comparisons. -/
abbrev evalHomomorphism : SymmetricMonoidalHomomorphism P.Free M where
  toSymmetricMonoidalHomomorphismData := evalData I
  hta1 a b c d :=
    idData_hta1 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word) (I.evalObj d.word)
  hta2 a b := idData_hta2 (I.evalObj a.word) (I.evalObj b.word)
  bha1 a b c := idData_bha1 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  bha2 a b c := idData_bha2 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  sha1 a b := idData_sha1 (I.evalObj a.word) (I.evalObj b.word)

end SymmetricMonoidalPresentation.Free

end Canon
