import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordSteps

/-!
# Words that act on modules

The values of all words on modules, with those of a further label, are one structure: the values of
a word with a further factor are those of the word on the values of the further label.

## Main definitions and results

* `MainEquivalence.LabelWord.IsWordStep`: a further label acts first.
* `MainEquivalence.LabelWord.ActingWords`: words that act on modules.
* `MainEquivalence.LabelWord.exists_actingWords`: their existence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

namespace MainEquivalence.LabelWord

open NewLabels (actMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {B : Prestack k} {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}

section Step

variable {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱} {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞} {N}

/-- The value of a word on the value `W` of the further label `U` is that of the word with the
further factor `U` of its first label: **the further label acts first**. -/
structure IsWordStep (v : ColourValues P P' c
      (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ colours (x := x) K V) (CategoryTheory.Prod.snd _ _ ⋙ M) N)
    (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U))) M (W ⋙ M))
    (a : LabelWord x 𝒱) (i : W ⋙ atWord 𝒞 a ⋙ N ≅ atWord 𝒞 ((mul U).obj a) ⋙ N) : Prop where
  isHomLift (T : 𝒞) : P'.IsHomLift (𝟙 (PlainOperator.moduleObject (a.length + 1))) (i.hom.app T)
  actInTurn : K.ActInTurn (joinedColour V U a) v₁ (v.restrict (W ⋙ atWord 𝒞 a))
    (v.restrict (atWord 𝒞 ((mul U).obj a))) i

end Step

/-- **Words that act on the modules `M`.**  Their labels are contravariant in the functor `V`.  The
further label `U` acts by the functor `W`. -/
structure ActingWords (P' : 𝒴 ⥤ PlainOperator.{u + 1}) (c : 𝒴 ⥤ 𝒳)
    (K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
      (secondLabels X B)) (x : point k ⟶ schemeDeRham X) (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal]
    (U : 𝒱) (M : 𝒞 ⥤ 𝒴) (W : 𝒞 ⥤ 𝒞) where
  /-- The values of the words. -/
  value : (Paths (LabelWord x 𝒱))ᵒᵖ × 𝒞 ⥤ 𝒴
  /-- They are the values of the colours of the words. -/
  colourValues : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ colours (x := x) K V) (CategoryTheory.Prod.snd _ _ ⋙ M) value
  /-- The values of the further label. -/
  labelValues : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U))) M (W ⋙ M)
  /-- The further label acts first. -/
  step (a : LabelWord x 𝒱) : W ⋙ atWord 𝒞 a ⋙ value ≅ atWord 𝒞 ((mul U).obj a) ⋙ value
  isWordStep (a : LabelWord x 𝒱) : IsWordStep colourValues labelValues a (step a)

variable {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal] {U : 𝒱} {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}

/-- **Words act on modules** if a further label does. -/
theorem exists_actingWords (hP : SplitsColours P) (hc : IsColouring P P' c)
    (hM : ∀ {T T' : 𝒞} (f : T ⟶ T'), P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (M.map f))
    (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U))) M (W ⋙ M)) :
    Nonempty (ActingWords P' c K x V U M W) := by
  obtain ⟨N, ⟨v⟩⟩ := exists_colourValues (x := x) K V hc hM
  choose i hi h using fun a => exists_wordStep V hP hc K v v₁ hM a
  exact ⟨⟨N, v, v₁, i, fun a => ⟨hi a, h a⟩⟩⟩

end MainEquivalence.LabelWord

end
