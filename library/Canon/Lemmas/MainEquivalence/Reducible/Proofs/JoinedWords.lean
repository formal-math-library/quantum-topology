import Canon.Lemmas.MainEquivalence.Commutators.Proofs.OrderedTriples
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheafJoins
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemColourSteps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordDuals

/-!
# The colour of a word beside a further label, as a join

A further label is at the first point of a word.  Its colour and that of the word have a product,
which is the colour of the word with a further factor.  As a colour, this product is a join.

## Main results

* `MainEquivalence.LabelWord.unionValues_eq`: products of values, restricted to a graph.
* `MainEquivalence.LabelWord.exists_join_joinedColour`: **the product is a join.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Opposite NewLabels
open CategoryTheory.Functor.LaxMonoidal (μ)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

namespace MainEquivalence.LabelWord

private theorem eqToHom_tensor_comp {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]
    {C C' D₁ D₂ D' E : 𝒮} (q : C' = C) (p : D₁ = D₂) (p' : D₂ = D') (r : D₁ = D')
    (m : C ⊗ D' ≅ E) : (eqToHom q ⊗ₘ eqToHom p) ≫ (whiskerLeftIso C (eqToIso p') ≪≫ m).hom =
      (eqToHom q ⊗ₘ eqToHom r) ≫ m.hom := by
  subst q p p'
  simp

private theorem eqToHom_tensor_comp' {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]
    {C C' D₁ D' E : 𝒮} (q' : C = C') (q : C' = C) (r : D₁ = D') (m : C ⊗ D' ⟶ E) :
    (eqToHom q' ⊗ₘ 𝟙 D₁) ≫ (eqToHom q ⊗ₘ eqToHom r) ≫ m = C ◁ eqToHom r ≫ m := by
  subst q r
  simp

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal] (U : 𝒱) (a : LabelWord x 𝒱)

private theorem μ_comp_unionValues {Y Y₀ Z : Prestack k} {φ : Y ⟶ Z} {s : Z ⟶ Y} {f : Z ⟶ Y₀}
    (hs : φ ≫ s = 𝟙 Y) {v : Fin (a.length + 1) → (Y ⟶ B)} {v₀ : Y₀ ⟶ B}
    (h : ∀ j, (φ ≫ s) ≫ v j = v j) (h₀ : (φ ≫ f) ≫ v₀ = v 0) {p q} :
    μ (colourPullback φ) _ _ ≫ unionValues (V := V) U a h h₀ =
      (eqToHom q ⊗ₘ eqToHom p) ≫ a.valuesMul V U v := by
  unfold unionValues
  rw [Functor.Monoidal.μ_δ_assoc]
  refine congrArg (fun t => (t ⊗ₘ _) ≫ _) ?_
  simp only [pullProduct_of_id hs, inv_eqToHom]
  exact eqToHom_trans _ _

attribute [local instance] quasicategory_dgAlgebra

/-- The values of a word beside a further value, restricted to a graph. -/
theorem unionValues_eq {Y Y₀ Z : Prestack k} {φ : Y ⟶ Z} {s : Z ⟶ Y} {f : Z ⟶ Y₀}
    (hs : φ ≫ s = 𝟙 Y) {v : Fin (a.length + 1) → (Y ⟶ B)} {v₀ : Y₀ ⟶ B}
    (h : ∀ j, (φ ≫ s) ≫ v j = v j) (h₀ : (φ ≫ f) ≫ v₀ = v 0)
    (p : ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map (φ ≫ f)).obj
      ((colourPullback v₀).obj (V.obj (op U))) = (colourPullback (v 0)).obj (V.obj (op U))) :
    unionValues (V := V) U a h h₀ =
      ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).graphProduct hs f
        ((colourPullback v₀).obj (V.obj (op U))) (a.valuesAt V v)).hom ≫
          _ ◁ eqToHom p ≫ a.valuesMul V U v := by
  have hB := colourPullback_obj_of_id (rfl : 𝟙 Y = 𝟙 Y) (a.valuesAt V v)
  have d := (colourPullback_obj_of_comp hs (a.valuesAt V v)).symm.trans hB
  have d' := (colourPullback_obj_of_comp (rfl : φ ≫ f = _)
    ((colourPullback v₀).obj (V.obj (op U)))).symm
  have key := (isStrict_colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).comp_graphProduct
    hs f (A := (colourPullback v₀).obj (V.obj (op U))) (B := a.valuesAt V v) hB (e := rfl)
    (e' := rfl) (d := d) (d' := d')
  rw [eqToHom_refl, eqToHom_refl, id_tensorHom_id, Category.id_comp] at key
  refine (cancel_epi (μ (colourPullback φ) _ _)).1 ((μ_comp_unionValues V U a hs h h₀ (q := d)
    (p := d'.trans p)).trans (Eq.trans ?_ ((congrArg (· ≫ (_ ◁ eqToHom p ≫ a.valuesMul V U v))
      key).symm.trans (Category.assoc _ _ _))))
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  exact congrArg (fun t => (_ ⊗ₘ t) ≫ _) (eqToHom_trans d' p).symm

private theorem eq_graphProduct {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ Prestack k}
    {first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
    {second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y} {Q : NewLabels.{u + 1} (0 + 1)}
    (hs : Y.map ((joinMarks 0).app Q).op ≫ second.app (op ((withFirst 0).obj Q)) = 𝟙 _)
    {v : Fin (a.length + 1) → (Y.obj (op ((forgetMarks (0 + 1)).obj Q)) ⟶ B)}
    {v₀ : Y.obj (op ⟨0, Fin.elim0⟩) ⟶ B}
    (h : ∀ j, (Y.map ((joinMarks 0).app Q).op ≫ second.app (op ((withFirst 0).obj Q))) ≫ v j = v j)
    (h₀ : (Y.map ((joinMarks 0).app Q).op ≫ first.app (op ((withFirst 0).obj Q))) ≫ v₀ = v 0)
    {C E D' : sheafColours (Y.obj (op ((forgetMarks (0 + 1)).obj Q)))}
    {D : sheafColours (Y.obj (op ⟨0, Fin.elim0⟩))} (hC : C = a.valuesAt V v)
    (hE : E = valuesAt (x := x) V { a with labels := (U ⊗ a.labels.1, a.labels.2) } v)
    (hD : D = (colourPullback v₀).obj (V.obj (op U)))
    (hD' : D' = (colourPullback (v 0)).obj (V.obj (op U)))
    (p : ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map
      (Y.map ((joinMarks 0).app Q).op ≫ first.app (op ((withFirst 0).obj Q)))).obj D = D')
    {e : ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map
        (Y.map ((joinMarks 0).app Q).op)).obj
      (((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map
          (second.app (op ((withFirst 0).obj Q)))).obj C ⊗
        ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map
          (first.app (op ((withFirst 0).obj Q)))).obj D) ≅ E}
    (he : HEq e.hom (unionValues (V := V) U a h h₀)) {m : C ⊗ D' ≅ E}
    (hm : HEq m.hom (a.valuesMul V U v)) :
    e = (colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).graphProduct hs
        (first.app (op ((withFirst 0).obj Q))) D C ≪≫ (whiskerLeftIso _ (eqToIso p) ≪≫ m) := by
  subst hC hE hD hD'
  refine Iso.ext ((eq_of_heq he).trans ((unionValues_eq V U a hs h h₀ p).trans ?_))
  rw [← eq_of_heq hm]
  rfl

omit [MonoidalCategory 𝒱] [V.Monoidal] in
private theorem obj_graphSpread : ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map
      (graphSpread X B (a.labelSet 1))).obj (pointValue V U) =
    (colourPullback (entryValue X B (⟨0⟩ : Labels.{u} a.length))).obj (V.obj (op U)) :=
  (colourPullback_obj_of_comp (join_firstLabels X B a) _).symm

/-- The value of a further label, at the first label of a word. -/
theorem relabel_firstValue (n : ℕ) (L : sheafColours B) :
    (sheafRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (firstLabel n)).obj
        ((colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).obj L) =
      (colourPullback (entryValue X B (⟨0⟩ : Labels.{u} n))).obj L :=
  (colourPullback_obj_of_comp (SatakeTheory.Tori.spreadDiagonal_entryValue X B
    (fun j : Labels.{u} 0 => (⟨firstLabel n j.down⟩ : Labels.{u} n)) ⟨0⟩) L).symm

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒪 : ℕ → Type*}
  [∀ n, Category* (𝒪 n)] {O : ∀ n, 𝒪 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X B P O}

private theorem heq_joinedColour :
    HEq (joinedColour (hm := isCoCartesianFamily_moduleFamilyProj k) V U a).hom
      (unionValues (V := V) U a (join_secondLabels X B a) (join_firstLabels X B a)) :=
  HEq.rfl

private theorem joinedColour_eq :
    joinedColour (hm := isCoCartesianFamily_moduleFamilyProj k) (X := X) V U a =
      (colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).graphProduct
        (joinMarks_allLabels X B (a.labelSet 1))
        ((firstLabels X B).app (op ((withFirst 0).obj (a.labelSet 1)))) (pointValue V U)
        (a.colour V) ≪≫ (whiskerLeftIso _ (eqToIso (obj_graphSpread V U a)) ≪≫
          @asIso _ _ _ _ (a.colourMul V U) (isIso_valuesMul V U a _)) := by
  refine @eq_graphProduct _ _ _ _ _ _ _ _ _ V _ U a (labelledSpreads X B)
    (firstLabels X B) (secondLabels X B) (a.labelSet 1) (joinMarks_allLabels X B (a.labelSet 1))
    _ _ (join_secondLabels X B a) (join_firstLabels X B a) (a.colour V)
    (((mul U).obj a).colour V) _ (pointValue V U) ?_ ?_ ?_ ?_ (obj_graphSpread V U a)
    (joinedColour V U a) (heq_joinedColour V U a)
    (@asIso _ _ _ _ (a.colourMul V U) (isIso_valuesMul V U a _)) ?_
  exacts [rfl, rfl, rfl, rfl, HEq.rfl]

/-- **The colour of a word beside a further label** is a join. -/
theorem exists_join_joinedColour (hP : HasTuples P) {T₀ : 𝒳}
    {t₁ : T₀ ⟶ ((R.sheafColours rfl).colour ⟨0, Fin.elim0⟩).obj (pointValue V U)}
    {t₂ : T₀ ⟶ ((R.sheafColours rfl).colour ((forgetMarks 1).obj (a.labelSet 1))).obj (a.colour V)}
    (ht₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) t₁)
    (ht₂ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) t₂)
    (hs : AreJointlySurjective (firstLabel a.length) id)
    (E : SheafPair R (r := 0) (s := a.length) (pointValue V U) (a.colour V)) {τ : T₀ ⟶ E.tuple}
    (h₁ : τ ≫ E.fst = t₁) (h₂ : τ ≫ E.snd = t₂) :
    ∃ b : (sheafRelabel id).obj (a.colour V) ⊗
        (sheafRelabel (firstLabel a.length)).obj (pointValue V U) ⟶ ((mul U).obj a).colour V,
      (∃ e, (eqToHom (obj_sheafRelabel_id _).symm ⊗ₘ 𝟙 _) ≫ b =
        _ ◁ eqToHom e ≫ a.colourMul V U) ∧
      (R.sheafColours rfl).join (joinedColour V U a) ht₁ ht₂ =
        τ ≫ (E.join hs (Equiv.refl _)).total ≫ (R.colour a.length).map b := by
  obtain ⟨τ', e₁, e₂, e₃⟩ := exists_graphColour_eq (Q := a.labelSet 1) rfl ht₁ ht₂ hP E
  obtain rfl := E.hom_ext hP (e₁.trans h₁.symm) (e₂.trans h₂.symm)
  have r := relabel_firstValue (X := X) a.length (V.obj (op U))
  refine ⟨(eqToHom (obj_sheafRelabel_id _) ⊗ₘ eqToHom r) ≫ a.colourMul V U,
    ⟨r, eqToHom_tensor_comp' _ _ _ _⟩, ?_⟩
  rw [joinedColour_eq]
  exact (e₃ _ hs (p := r.trans (obj_graphSpread V U a).symm) (q := obj_sheafRelabel_id _)).trans
    (congrArg (fun b => τ' ≫ _ ≫ (R.colour a.length).map b) (eqToHom_tensor_comp _ _ _ _ _))

end MainEquivalence.LabelWord

end
