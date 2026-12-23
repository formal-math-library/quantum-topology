import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedFactors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedTotals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ThreeInTurn

/-!
# Words beside a further label, where all labels are equal

The colour of a word beside that of a further label is the colour of a longer word.  Where all
labels are equal, this is the product of the values of two labels at one point.

## Main results

* `MainEquivalence.LabelWord.join_comp_toTotal`: for the colours of words.
* `MainEquivalence.LabelWord.join_comp_toTotalWith`: the same with factors from the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)
open NewLabels (forgetMarks joinMarks withFirst keepLabels keepFurther allMarked)

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B : Prestack k}
  (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided] {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (K : SheafColours P (colourPullbacks hm)
    (labelledSpreads X B) (firstLabels X B) (secondLabels X B))

/-- Maps of the first factor, one after the other. -/
private theorem comp_whiskerRight_of_eq {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]
    {S Y Y' Z W : 𝒞} {j : S ⟶ Y' ⊗ W} {f : S ⟶ Y ⊗ W} {g : Y ⟶ Y'} (h : j = f ≫ g ▷ W)
    (i : Y' ⟶ Z) : j ≫ i ▷ W = f ≫ (g ≫ i) ▷ W := by
  simp [h]

section Spreads

variable {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q')
  {A : sheafColours ((labelledSpreads X B).obj (op ⟨0, Fin.elim0⟩))} {C D : spreadColours X B Q}
  {C' D' D₁ : spreadColours X B Q'} (i : D₁ ≅ D')
  {f : (colourPullback (spreadOf X B t)).obj C ⟶ C'} (hf : IsIso f)
  {g : (colourPullback (spreadOf X B t)).obj D ⟶ D'}

include hf in
/-- The product of a sheaf with a further one, where labels come together, followed by an
isomorphism. -/
theorem join_comp_overSpread_trans {e : besideFurther C A ≅ D} {e' : besideFurther C' A ≅ D₁}
    (h : (colourPullback (spreadOf X B t)).map e.hom ≫ g = mapBesideFurther t f ≫ e'.hom ≫ i.hom)
    {T T' : 𝒳} {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A}
    {b₀ : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj C}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj A}
    {b₁ : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj C'}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b₁)
    {l : T ⟶ T'} (h₁ : l ≫ a₁ = a₀)
    (h₂ : l ≫ b₁ = b₀ ≫ K.arrow ((forgetMarks 1).map t) rfl f) :
    K.join e ha₀ hb₀ ≫ K.arrow ((forgetMarks 1).map t) rfl g =
      l ≫ K.join e' ha₁ hb₁ ≫ (K.colour ((forgetMarks 1).obj Q')).map i.hom :=
  (join_comp_overSpread t K e (e' ≪≫ i) h ha₀ hb₀ ha₁ hb₁ h₁ h₂).trans
    (congrArg (l ≫ ·) (K.join_trans e' i ha₁ hb₁))

variable (C A) in
/-- The product of the factors from the point of a sheaf and a further one. -/
def besideFactors {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'') :
    besideFurther (withFactor E' C) (withFactor E A) ⟶ withFactor E'' (besideFurther C A) :=
  joinWithFactors m (joinSpread X B Q) (otherSpread X B Q) (furtherSpread X B Q) C A

include hf in
/-- The same with factors from the point. -/
theorem join_comp_overSpread_with {E E' E'' : sheafColours (point k)} {m : E' ⊗ E ⟶ E''}
    {e : besideFurther C A ⟶ D} {e' : besideFurther C' A ⟶ D₁}
    (h : (colourPullback (spreadOf X B t)).map e ≫ g = mapBesideFurther t f ≫ e' ≫ i.hom)
    {j : besideFurther (withFactor E' C) (withFactor E A) ≅ withFactor E'' D}
    (hj : j.hom = besideFactors A C m ≫ e ▷ _)
    {j' : besideFurther (withFactor E' C') (withFactor E A) ≅ withFactor E'' D₁}
    (hj' : j'.hom = besideFactors A C' m ≫ e' ▷ _)
    {T T' : 𝒳} {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E A)}
    {b₀ : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj (withFactor E' C)}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E A)}
    {b₁ : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj (withFactor E' C')}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b₁)
    {l : T ⟶ T'} (h₁ : l ≫ a₁ = a₀)
    (h₂ : l ≫ b₁ = b₀ ≫ K.arrow ((forgetMarks 1).map t) rfl (mapWithFactor E' f)) :
    K.join j ha₀ hb₀ ≫ K.arrow ((forgetMarks 1).map t) rfl (mapWithFactor E'' g) =
      l ≫ K.join j' ha₁ hb₁ ≫ (K.colour ((forgetMarks 1).obj Q')).map (i.hom ▷ _) := by
  refine join_comp_overSpread_trans K t (whiskerRightIso i _) (isIso_mapWithFactor E' f) ?_ ha₀ hb₀
    ha₁ hb₁ h₁ h₂
  exact map_joinWithFactors t m h hj (comp_whiskerRight_of_eq hj' i.hom)

end Spreads

/-- **A further label of a word, where all labels are equal**, is a further factor of the product of
the labels. -/
theorem join_comp_toTotal (U : 𝒱) (a : LabelWord x 𝒱) {T T' : 𝒳}
    {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U)}
    {b₀ : T ⟶ (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V)}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U)}
    {b₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (pointValue V a.total.unop)}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {l : T ⟶ T'} (h : l ≫ a₁ = a₀) (h' : l ≫ b₁ = b₀ ≫ a.toTotal V K) :
    K.join (joinedColour V U a) ha₀ hb₀ ≫ ((mul U).obj a).toTotal V K =
      l ≫ K.join (joinedPoint V U a.total.unop) ha₁ hb₁ ≫
        (pointColours V K).map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  have : IsIso (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) :=
    inferInstanceAs (IsIso ((α_ _ _ _).inv ≫ μ (𝟭 𝒱ᵒᵖ) (op U) (op a.labels.1) ▷ _))
  exact join_comp_overSpread_trans K a.allMarks
    ((V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).mapIso
      (asIso (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ))) (a.isIso_pullTotal V a.spreadOf_allMarks)
    (map_joinedColour_comp_pullTotal V U a) ha₀ hb₀ ha₁ hb₁ h h'

set_option maxHeartbeats 400000 in -- pullbacks of sheaves are compared
/-- The same with factors from the point. -/
theorem join_comp_toTotalWith (U : 𝒱) (a : LabelWord x 𝒱) {E E' E'' : sheafColours (point k)}
    (m : E' ⊗ E ≅ E'') {T T' : 𝒳}
    {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U))}
    {b₀ : T ⟶ (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (withFactor E' (a.colour V))}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U))}
    {b₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (withFactor E' (pointValue V a.total.unop))}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {l : T ⟶ T'} (h : l ≫ a₁ = a₀) (h' : l ≫ b₁ = b₀ ≫ a.toTotalWith V K E') :
    K.join (joinedColourWith V U a m) ha₀ hb₀ ≫ ((mul U).obj a).toTotalWith V K E'' =
      l ≫ K.join (joinedPointWith V U a.total.unop m) ha₁ hb₁ ≫
        (pointColoursWith V K E'').map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  have : IsIso (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) :=
    inferInstanceAs (IsIso ((α_ _ _ _).inv ≫ μ (𝟭 𝒱ᵒᵖ) (op U) (op a.labels.1) ▷ _))
  exact join_comp_overSpread_with K a.allMarks (A := pointValue V U) (C := a.colour V)
    (C' := pointValue V a.total.unop) (D := ((mul U).obj a).colour V)
    ((V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).mapIso
      (asIso (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ))) (a.isIso_pullTotal V a.spreadOf_allMarks)
    (map_joinedColour_comp_pullTotal V U a) rfl rfl ha₀ hb₀ ha₁ hb₁ h h'

end MainEquivalence.LabelWord

end
