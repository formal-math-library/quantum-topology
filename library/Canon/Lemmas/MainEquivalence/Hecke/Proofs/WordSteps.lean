import Canon.Lemmas.MainEquivalence.Hecke.ChangedColourValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursOfWords
import Canon.Lemmas.MainEquivalence.Hecke.SheavesInTurn
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColourUnions

/-!
# A further label of a word acts first

The colour of a word with a further factor of its first label is the product of the colour of the
word with the further label.  So its value on a module is the value of the word on the value of the
further label, naturally in the module.

## Main definitions and results

* `MainEquivalence.LabelWord.joinedColour`: the product of the two colours.
* `MainEquivalence.LabelWord.exists_wordStep`: the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace MainEquivalence.LabelWord

open NewLabels (actMarked joinMarks withFirst)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*}

section Labels

variable (X) (B : Prestack k) (a : LabelWord x 𝒱)

/-- The labels of a word, among those that it has together with a further label. -/
theorem join_secondLabels (j : Fin (a.length + 1)) :
    ((labelledSpreads X B).map ((joinMarks 0).app (a.labelSet 1)).op ≫
      (secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1)))) ≫
        entryValue X B (⟨j⟩ : Labels.{u} a.length) = entryValue X B ⟨j⟩ := by
  have h : Sum.elim (a.labelSet 1).label id ((unionLabels 0 a.length).symm
      (unionLabels 0 a.length (.inr j))) = j := by
    rw [Equiv.symm_apply_apply]
    rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadDiagonal_entryValue X B _ _)).trans
    ((spreadDiagonal_entryValue X B _ _).trans (congrArg (entryValue X B) ?_)))
  exact congrArg ULift.up h

/-- The further label is at the first one of the word. -/
theorem join_firstLabels : ((labelledSpreads X B).map ((joinMarks 0).app (a.labelSet 1)).op ≫
    (firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1)))) ≫
      entryValue X B (⟨0⟩ : Labels.{u} 0) = entryValue X B ⟨0⟩ := by
  have h : Sum.elim (a.labelSet 1).label id ((unionLabels 0 a.length).symm
      (unionLabels 0 a.length (.inl 0))) = 0 := by
    rw [Equiv.symm_apply_apply]
    rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadDiagonal_entryValue X B _ _)).trans
    ((spreadDiagonal_entryValue X B _ _).trans (congrArg (entryValue X B) ?_)))
  exact congrArg ULift.up h

end Labels

variable [Category* 𝒱] [MonoidalCategory 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B)

/-- The value of a label at one point. -/
abbrev pointValue (U : 𝒱) : sheafColours (spreadPrestack X B (Labels.{u} 0)) :=
  (colourPullback (entryValue X B ⟨0⟩)).obj (V.obj (op U))

variable [V.Monoidal]

/-- **The colour of a word beside that of a further label** at its first point. -/
def joinedColour (U : 𝒱) (a : LabelWord x 𝒱) : ((colourPullbacks hm).map
    ((labelledSpreads X B).map ((joinMarks 0).app (a.labelSet 1)).op)).obj
      (((colourPullbacks hm).map
          ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj (a.colour V) ⊗
        ((colourPullbacks hm).map
          ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj (pointValue V U)) ≅
      ((mul U).obj a).colour V :=
  @asIso _ _ _ _ (unionValues (V := V) U a (join_secondLabels X B a) (join_firstLabels X B a))
    (isIso_unionValues U a (join_secondLabels X B a) (join_firstLabels X B a))

/-- The place of a word among all words. -/
abbrev atWord (𝒞 : Type*) [Category* 𝒞] (a : LabelWord x 𝒱) : 𝒞 ⥤ (Paths (LabelWord x 𝒱))ᵒᵖ × 𝒞 :=
  CategoryTheory.Prod.sectR (op a : (Paths (LabelWord x 𝒱))ᵒᵖ) 𝒞

variable {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  (hP : SplitsColours P) (hc : IsColouring P P' c) (K : SheafColours P (colourPullbacks hm)
    (labelledSpreads X B) (firstLabels X B) (secondLabels X B)) {M : 𝒞 ⥤ 𝒴} {N}
  (v : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ colours (x := x) K V) (CategoryTheory.Prod.snd _ _ ⋙ M) N)
  {U : 𝒱} {W : 𝒞 ⥤ 𝒞}
  (v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U))) M (W ⋙ M))

include hP hc in
/-- **A further label of a word acts first**: the value of a word with a further factor `U` of its
first label on `M T` is the value of the word on `M (W T)`, where `M (W T)` is the value of `U`. -/
theorem exists_wordStep (hM : ∀ {T T' : 𝒞} (f : T ⟶ T'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (M.map f)) (a : LabelWord x 𝒱) :
    ∃ i : W ⋙ atWord 𝒞 a ⋙ N ≅ atWord 𝒞 ((mul U).obj a) ⋙ N,
      (∀ T, P'.IsHomLift (𝟙 (PlainOperator.moduleObject (a.length + 1))) (i.hom.app T)) ∧
        K.ActInTurn (joinedColour V U a) v₁ (v.restrict (W ⋙ atWord 𝒞 a))
          (v.restrict (atWord 𝒞 ((mul U).obj a))) i :=
  K.exists_actInTurn (joinedColour V U a) hP hc v₁ (v.restrict (W ⋙ atWord 𝒞 a))
    (v.restrict (atWord 𝒞 ((mul U).obj a))) hM

end MainEquivalence.LabelWord

end
