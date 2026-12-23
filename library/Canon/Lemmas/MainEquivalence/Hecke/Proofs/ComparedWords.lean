import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordSteps

/-!
# Comparisons of the colours of words

Words of labels have colours in two families.  The colours of the second one have a factor from the
point, which depends on the degree of the word.  Comparisons of these colours are natural if they
commute with the maps of words, and with a further factor of the first label.

## Main definitions

* `MainEquivalence.LabelWord.joinedColourWith`: a further label beside a word, with factors from the
  point.
* `MainEquivalence.LabelWord.ComparedWords`: natural comparisons of the colours of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks joinMarks withFirst keepLabels keepFurther)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

section Factors

variable {Y Z Y₀ Y₁ : Prestack k} {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'')
  (φ : Y ⟶ Z) (s : Z ⟶ Y₁) (f : Z ⟶ Y₀)

/-- The factors from the point of two sheaves come together in their product. -/
def joinWithFactors (A : sheafColours Y₁) (A' : sheafColours Y₀) :
    (colourPullback φ).obj ((colourPullback s).obj (withFactor E' A) ⊗
      (colourPullback f).obj (withFactor E A')) ⟶
        withFactor E'' ((colourPullback φ).obj ((colourPullback s).obj A ⊗
          (colourPullback f).obj A')) :=
  (colourPullback φ).map ((mapWithFactor E' (𝟙 _) ⊗ₘ mapWithFactor E (𝟙 _)) ≫
    tensorμ _ _ _ _ ≫ _ ◁ (μ (colourPullback (toPoint Z)) _ _ ≫ (colourPullback _).map m)) ≫
      mapWithFactor E'' (𝟙 _)

instance isIso_joinWithFactors [IsIso m] (A : sheafColours Y₁) (A' : sheafColours Y₀) :
    IsIso (joinWithFactors m φ s f A A') := by
  unfold joinWithFactors
  have : IsIso (tensorμ ((colourPullback s).obj A) ((colourPullback (toPoint Z)).obj E')
      ((colourPullback f).obj A') ((colourPullback (toPoint Z)).obj E)) :=
    ⟨tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  infer_instance

end Factors

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Joined

variable {B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal]

/-- **The colour of a word beside that of a further label** at its first point, with factors from
the point. -/
def joinedColourWith (U : 𝒱) (a : LabelWord x 𝒱) {E E' E'' : sheafColours (point k)}
    (m : E' ⊗ E ≅ E'') : ((colourPullbacks hm).map
      ((labelledSpreads X B).map ((joinMarks 0).app (a.labelSet 1)).op)).obj
        (((colourPullbacks hm).map
            ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj
              (withFactor E' (a.colour V)) ⊗
          ((colourPullbacks hm).map
            ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))).obj
              (withFactor E (pointValue V U))) ≅
      withFactor E'' (((mul U).obj a).colour V) :=
  @asIso _ _ _ _ (joinWithFactors m.hom
      ((labelledSpreads X B).map ((joinMarks 0).app (a.labelSet 1)).op)
      ((secondLabels X B).app (op ((withFirst 0).obj (a.labelSet 1))))
      ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1)))) (a.colour V)
        (pointValue V U)) (isIso_joinWithFactors m.hom _ _ _ _ _) ≪≫
    whiskerRightIso (joinedColour V U a) _

end Joined

variable [BraidedCategory 𝒱] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} (R₁ : ColourReadings hlift hfac P₁)
  (R₂ : ColourReadings hlift hfac P₂) {B₁ B₂ : Prestack k}
  (K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁))
  (K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)) (V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁) [V₁.Braided] (V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂)
  [V₂.Braided] (J : Discrete ℕ ⥤ sheafColours (point k)) [J.Monoidal]

/-- **Comparisons of the colours of words**, for the words `a` with `𝒟 w a`, where the colours of
the second family have the factor `J w`.  They commute with the maps of words, and with a further
factor `U` of the first label. -/
structure ComparedWords (𝒟 : ℕ → LabelWord x 𝒱 → Prop) (U : 𝒱) (m : ℕ) where
  /-- The comparison of the colours of a word. -/
  word {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a) : ColourComparison R₁ R₂
    ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
    ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱))))
  /-- The comparison of the colours of the further label. -/
  label : ColourComparison R₁ R₂ ((K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁ U))
    ((K₂.colour ⟨0, Fin.elim0⟩).obj (withFactor (J.obj ⟨m⟩) (pointValue V₂ U)))
  commutes {w : ℕ} {a b : LabelWord x 𝒱} (h : 𝒟 w a) (h' : 𝒟 w b) (i : a ⟶ b) :
    (word h').Commutes (word h) ((colours K₁ V₁).map (Quiver.Hom.op (V := Paths _) i.toPath))
      ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).map (Quiver.Hom.op (V := Paths _) i.toPath))
  step {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a) (h' : 𝒟 (w + m) ((mul U).obj a)) {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₁)
    {T₂ a₂ b₂}
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₂)
    {c : ColourComparison R₁ R₂ T₁ T₂}
    (_ : c.Commutes label a₁ a₂) (_ : c.Commutes (word h) b₁ b₂) :
    c.Commutes (word h') (K₁.join (joinedColour V₁ U a) ha₁ hb₁)
      (K₂.join (joinedColourWith V₂ U a (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩)) ha₂ hb₂)

end MainEquivalence.LabelWord

end
