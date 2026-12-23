import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheavesAtLabels

/-!
# Comparisons of the colours of labels

The values of labels at one point have colours in two families, where those of the second one have a
factor from the point.

## Main definitions

* `MainEquivalence.LabelWord.joinedPoint`: two labels at one point.
* `MainEquivalence.LabelWord.ComparedLabels`: natural comparisons of the colours of labels.
* `MainEquivalence.LabelWord.ComparedLabels.Multiplies`: comparisons whose products with them are of
  this kind.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks joinMarks withFirst keepLabels keepFurther allMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Joined

variable {B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal]

/-- The product of the values of two labels at one point is that of their product. -/
def pointProduct (U p : 𝒱) :
    pointValue (X := X) V U ⊗ pointValue V p ≅ pointValue V (U ⊗ p) :=
  Functor.Monoidal.μIso (V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))) (op U) (op p)

/-- **The values of two labels** at one point are that of their product. -/
def joinedPoint (U p : 𝒱) : ((colourPullbacks hm).map
      ((labelledSpreads X B).map ((joinMarks 0).app (allMarked 0)).op)).obj
        (((colourPullbacks hm).map
            ((secondLabels X B).app (op ((withFirst 0).obj (allMarked 0))))).obj
              (pointValue (X := X) V p) ⊗
          ((colourPullbacks hm).map
            ((firstLabels X B).app (op ((withFirst 0).obj (allMarked 0))))).obj
              (pointValue V U)) ≅ pointValue V (U ⊗ p) :=
  TensorPullback.diagonalProduct (colourPullbacks hm) (joinMarks_firstLabels X B 0)
    (joinMarks_secondLabels X B 0) (pointValue V U) (pointValue V p) ≪≫ pointProduct V U p

/-- The values of two labels at one point, with factors from the point. -/
def joinedPointWith (U p : 𝒱) {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ≅ E'') :
    ((colourPullbacks hm).map
      ((labelledSpreads X B).map ((joinMarks 0).app (allMarked 0)).op)).obj
        (((colourPullbacks hm).map
            ((secondLabels X B).app (op ((withFirst 0).obj (allMarked 0))))).obj
              (withFactor E' (pointValue (X := X) V p)) ⊗
          ((colourPullbacks hm).map
            ((firstLabels X B).app (op ((withFirst 0).obj (allMarked 0))))).obj
              (withFactor E (pointValue V U))) ≅ withFactor E'' (pointValue V (U ⊗ p)) :=
  @asIso _ _ _ _ (joinWithFactors m.hom
      ((labelledSpreads X B).map ((joinMarks 0).app (allMarked 0)).op)
      ((secondLabels X B).app (op ((withFirst 0).obj (allMarked 0))))
      ((firstLabels X B).app (op ((withFirst 0).obj (allMarked 0)))) (pointValue V p)
        (pointValue V U)) (isIso_joinWithFactors m.hom _ _ _ _ _) ≪≫
    whiskerRightIso (joinedPoint V U p) _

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

/-- **Comparisons of the colours of labels**, for the labels `p` of degree `w` with `𝒢 w p`, where
the colours of the second family have the factor `J w`.  They commute with the maps of labels, and
with products whose first factor is a given label `U` of degree `m`. -/
structure ComparedLabels (𝒢 : ℕ → 𝒱 → Prop) {U : 𝒱} {m : ℕ} (hU : 𝒢 m U) where
  /-- The comparison of the colour of a label. -/
  label {w : ℕ} {p : 𝒱} (h : 𝒢 w p) : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op p))
    ((pointColoursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op p))
  commutes {w : ℕ} {p p' : 𝒱} (h : 𝒢 w p) (h' : 𝒢 w p') (f : p ⟶ p') :
    (label h').Commutes (label h) ((pointColours V₁ K₁).map f.op)
      ((pointColoursWith V₂ K₂ (J.obj ⟨w⟩)).map f.op)
  step {w : ℕ} {p : 𝒱} (h : 𝒢 w p) (h' : 𝒢 (w + m) (U ⊗ p)) {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {T₂ a₂ b₂}
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₂)
    {c : ColourComparison R₁ R₂ T₁ T₂}
    (_ : c.Commutes (label hU) a₁ a₂) (_ : c.Commutes (label h) b₁ b₂) :
    c.Commutes (label h') (K₁.join (joinedPoint V₁ U p) ha₁ hb₁)
      (K₂.join (joinedPointWith V₂ U p (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩)) ha₂ hb₂)

variable {R₁ R₂ K₁ K₂ V₁ V₂ J}

/-- **The product of `x` with the comparison of the label `p`** is that of the label `V ⊗ p`. -/
def ComparedLabels.Multiplies {𝒢 : ℕ → 𝒱 → Prop} {U : 𝒱} {m : ℕ} {hU : 𝒢 m U}
    (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU) {V p : 𝒱} {d w : ℕ}
    (x : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op V))
      ((pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))) (h : 𝒢 w p) (h' : 𝒢 (w + d) (V ⊗ p)) :
    Prop :=
  ∀ {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {T₂ a₂ b₂}
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₂)
    {c : ColourComparison R₁ R₂ T₁ T₂}, c.Commutes x a₁ a₂ → c.Commutes (κ.label h) b₁ b₂ →
      c.Commutes (κ.label h') (K₁.join (joinedPoint V₁ V p) ha₁ hb₁)
        (K₂.join (joinedPointWith V₂ V p (Functor.Monoidal.μIso J ⟨w⟩ ⟨d⟩)) ha₂ hb₂)

end MainEquivalence.LabelWord

end
