import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedWords

/-!
# Values of words with factors from the point

Words act on modules.  The colours of the words have factors from the point, and so has that of a
further label.  Such colours act on other modules with the same values.

## Main definitions

* `MainEquivalence.LabelWord.ActsFirst`: a further label acts first, with factors from the point.
* `MainEquivalence.LabelWord.ActingWords.ValuesWith`: the values of words with factors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

namespace MainEquivalence.LabelWord

open NewLabels (actMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [BraidedCategory 𝒱]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U : 𝒱}
  {B : Prestack k} {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Braided] {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}

/-- **A further label of a word acts first**, with factors from the point. -/
def ActsFirst {E E' E'' : sheafColours (point k)} (e : E' ⊗ E ≅ E'') {M' : 𝒞 ⥤ 𝒴} {N}
    (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U)))) M
        (W ⋙ M'))
    (v : ColourValues P P' c
      (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
        (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K E')
          (CategoryTheory.Prod.snd _ _ ⋙ M') N)
    (v' : ColourValues P P' c
      (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
        (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K E'')
          (CategoryTheory.Prod.snd _ _ ⋙ M) N)
    (a : LabelWord x 𝒱) (i : W ⋙ atWord 𝒞 a ⋙ N ≅ atWord 𝒞 ((mul U).obj a) ⋙ N) : Prop :=
  K.ActInTurn (joinedColourWith V U a e) v₁ (v.restrict (W ⋙ atWord 𝒞 a))
    (v'.restrict (atWord 𝒞 ((mul U).obj a))) i

/-- **The values of words are those of the words with factors from the point**, on the modules
`L w`, where `J w` is the factor. -/
structure ActingWords.ValuesWith (J : Discrete ℕ ⥤ sheafColours (point k)) [J.Monoidal] (m : ℕ)
    (A : ActingWords P' c K x V U M W) (L : ℕ → 𝒞 ⥤ 𝒴) where
  /-- The values of the words. -/
  value (w : ℕ) : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K (J.obj ⟨w⟩))
        (CategoryTheory.Prod.snd _ _ ⋙ L w) A.value
  /-- The values of the further label. -/
  label (w : ℕ) : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (withFactor (J.obj ⟨m⟩) (pointValue V U)))) (L (w + m)) (W ⋙ L w)
  actsFirst (w : ℕ) (a : LabelWord x 𝒱) :
    ActsFirst (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩) (label w) (value w) (value (w + m)) a (A.step a)

end MainEquivalence.LabelWord

end
