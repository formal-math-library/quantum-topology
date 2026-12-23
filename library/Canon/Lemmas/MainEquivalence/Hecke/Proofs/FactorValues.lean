import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactorColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FirstValues

/-!
# The values of words with a factor from the point

The sheaves of words have a common factor from the point.  This factor acts first, and then the
words without it: the values are the same.

## Main definitions and results

* `MainEquivalence.LabelWord.factorColour`: a factor from the point as a sheaf at the first label.
* `MainEquivalence.LabelWord.exists_factorValues`: the values of words with such a factor.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

noncomputable section

namespace MainEquivalence.LabelWord

open NewLabels (actMarked forgetMarks withFirst joinMarks)

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {B : Prestack k} {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Braided]

variable (V) in
/-- **A factor from the point** as a further sheaf, at the first label of a word. -/
def factorColour (hm : IsCoCartesianFamily (moduleFamilyProj k)) (E : sheafColours (point k))
    (a : LabelWord x 𝒱) :
    ((colourPullbacks hm).map ((labelledSpreads X B).map ((joinMarks 0).app (a.labelSet 1)).op)).obj
      (((colourPullbacks hm).map
          ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj (a.colour V) ⊗
        ((colourPullbacks hm).map
          ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj
            (((colourPullbacks hm).map (toPoint _)).obj E)) ≅ withFactor E (a.colour V) :=
  (colourPullbacks hm).graphFactor (fun g => comp_toPoint g)
    (joinMarks_allLabels X B (a.labelSet 1))
    ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1)))) E (a.colour V)

/-- **The values of words with a factor from the point**: the factor acts first. -/
theorem exists_factorValues (hP : SplitsColours P) (hc : IsColouring P P' c)
    {E : sheafColours (point k)} {M M' : 𝒞 ⥤ 𝒴} {N}
    (hM' : ∀ {S T : 𝒞} (f : S ⟶ T), P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (M'.map f))
    (v : ColourValues P P' c
      (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
        (CategoryTheory.Prod.fst _ _ ⋙ colours (x := x) K V) (CategoryTheory.Prod.snd _ _ ⋙ M) N)
    (vE : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
        (((colourPullbacks hm).map (toPoint _)).obj E))) M' M) :
    ∃ v' : ColourValues P P' c
        (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
          (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K E)
            (CategoryTheory.Prod.snd _ _ ⋙ M') N,
      ∀ a : LabelWord x 𝒱, K.ActInTurn (factorColour V hm E a) vE
        (v.restrict (atWord 𝒞 a)) (v'.restrict (atWord 𝒞 a)) (Iso.refl _) := by
  exact SheafColours.exists_firstValues K (𝒱 := LabelWord x 𝒱) (r := 0)
    (Q := fun a => a.labelSet 1) (A := ((colourPullbacks hm).map (toPoint _)).obj E)
    (B := fun a => a.colour V) (C := fun a => withFactor E (a.colour V)) hP hc
    (q := fun i => Hom.labels 1 i)
    (s := fun i => overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (Hom.colourMap i))
    (fun i => isHomLift_overSpread K _ rfl _)
    (t := fun i => overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl
      (mapWithFactor E (Hom.colourMap i)))
    (fun i => isHomLift_overSpread K _ rfl _) (factorColour V hm E)
    (fun i _ _ _ _ ha₀ hb₀ _ _ ha₁ hb₁ _ hl h₁ h₂ =>
      K.join_mapWithFactor_comp hP (joinMarks_allLabels X B) E (Hom.labels 1 i)
        (s := (forgetMarks 0).map (Hom.labels 0 i)) rfl rfl (Hom.colourMap i) ha₀ hb₀ ha₁ hb₁ hl h₁
          h₂) hM' v vE

end MainEquivalence.LabelWord

end
