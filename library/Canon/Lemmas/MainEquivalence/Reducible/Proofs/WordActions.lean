import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingWords
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemComparisons

/-!
# The actions of the colours of words

Let words of labels act on modules.  The colour of a word acts on each module, whose label goes to
the first label of the word.

## Main definitions and results

* `MainEquivalence.LabelWord.wordAction`: the colour of a word acts on a module.
* `MainEquivalence.LabelWord.isMap_wordAction`: this is natural in the module.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence Opposite
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.MainEquivalence.SystemOp (relabel_restrict)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence.LabelWord

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}

/-- The labels of a module with one label, all at the first label of a word. -/
abbrev firstLabel (n : ℕ) (_ : Fin 1) : Fin (n + 1) := 0

/-- The value of a label at the first point, on local systems with points. -/
theorem restrict_firstValue (n : ℕ) (L : sheafColours B) :
    (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B n).obj
        ((colourPullback (entryValue X B (⟨0⟩ : Labels.{u} n))).obj L) =
      (systemRelabel (firstLabel n)).obj
        ((systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B 0).obj
          ((colourPullback (entryValue X B ⟨0⟩)).obj L)) :=
  (congrArg _ (colourPullback_obj_of_comp (SatakeTheory.Tori.spreadDiagonal_entryValue X B
    (fun j : Labels.{u} 0 => (⟨firstLabel n j.down⟩ : Labels.{u} n)) ⟨0⟩) L)).trans
      (relabel_restrict (firstLabel n) _)

variable {x : point k ⟶ schemeDeRham X} {𝒱 𝒳 𝒴 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒪 : ℕ → Type*} [∀ n, Category* (𝒪 n)]
  {O : ∀ n, 𝒪 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X B P O}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱}
  {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞} (A : ActingWords P' c (R.sheafColours rfl) x V U M W)

/-- **The colour of a word acts** on a module. -/
def wordAction (a : LabelWord x 𝒱) (Y : 𝒞) : ModuleAction P P' c id (firstLabel a.length)
    ((R.colour a.length).obj (a.colour V)) (M.obj Y) ((atWord 𝒞 a ⋙ A.value).obj Y) where
  pair := A.colourValues.pair.obj ((atWord 𝒞 a).obj Y)
  colour := A.colourValues.colour.app ((atWord 𝒞 a).obj Y)
  isHomLift_colour := A.colourValues.isHomLift_colour ((atWord 𝒞 a).obj Y)
  module := A.colourValues.toModule.app ((atWord 𝒞 a).obj Y)
  isStronglyCocartesian_module :=
    A.colourValues.isStronglyCocartesian_toModule ((atWord 𝒞 a).obj Y)
  value := A.colourValues.act.app ((atWord 𝒞 a).obj Y)
  isStronglyCocartesian_value := A.colourValues.isStronglyCocartesian_act ((atWord 𝒞 a).obj Y)

/-- The action of the colour of a word is natural in the module. -/
theorem isMap_wordAction (a : LabelWord x 𝒱) {Y Y' : 𝒞} (f : Y ⟶ Y') :
    (wordAction A a Y).IsMap (wordAction A a Y') ((R.colour a.length).map (𝟙 _)) (M.map f)
      ((atWord 𝒞 a ⋙ A.value).map f) := by
  have h := A.colourValues.isHomLift_pair ((atWord 𝒞 a).map f)
  refine ⟨A.colourValues.pair.map ((atWord 𝒞 a).map f), ?_,
    (A.colourValues.colour.hom.naturality ((atWord 𝒞 a).map f)).trans (congrArg (_ ≫ ·) ?_),
    A.colourValues.toModule.naturality ((atWord 𝒞 a).map f),
    (A.colourValues.act.naturality ((atWord 𝒞 a).map f)).symm⟩
  · refine (congrArg (P'.IsHomLift · _) ?_).mp h
    exact (labelSets 1 ⋙ NewLabels.besideMarked 1).map_id (op a)
  · exact ((colours (x := x) (R.sheafColours rfl) V).map_id (op a)).trans
      ((R.colour a.length).map_id _).symm

end MainEquivalence.LabelWord

end
