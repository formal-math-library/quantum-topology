import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DeterminedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColourMaps

/-!
# Comparisons of the colours of words and maps of words

A map of words restricts the colour of a word to equal labels, and then it is a map of sheaves.
Comparisons of the colours of words commute with such maps if those of the products of their labels
do, and if comparisons are determined where all labels are equal.

## Main results

* `MainEquivalence.LabelWord.exists_comp_eq_colours_map`: maps of words are restrictions and maps of
  sheaves.
* `MainEquivalence.LabelWord.commutes_colours_toPath`: comparisons commute with maps of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  InfinityCat

open LanglandsTheory (IsNodeBijective)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace SatakeTheory.SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{u} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q Q' : NewLabels.{u} 0}

/-- An arrow of colours is a restriction and then a map of sheaves, if its map of sheaves is an
isomorphism and then this map. -/
theorem exists_comp_eq_arrow (s : Q ⟶ Q') {φ : Y.obj (op Q') ⟶ Y.obj (op Q)} (hφ : Y.map s.op = φ)
    {A : 𝒜 (Y.obj (op Q))} {A' A'' : 𝒜 (Y.obj (op Q'))} {f : (F.map φ).obj A ⟶ A''}
    {g : (F.map φ).obj A ⟶ A'} (hg : IsIso g) {m : A' ⟶ A''} (h : g ≫ m = f) :
    ∃ (r : (K.colour Q).obj A ⟶ (K.colour Q').obj A') (f' : _ ⟶ (K.colour Q').obj A''),
      P.IsStronglyCocartesian (NewLabels.colour.map s) r ∧
        P.IsHomLift (𝟙 (NewLabels.colour.obj Q')) f' ∧ r ≫ f' = K.arrow s hφ f := by
  subst h
  refine ⟨K.arrow s hφ g, (K.colour Q').map m, K.isStronglyCocartesian_arrow hφ hg,
    K.isHomLift_map m, ?_⟩
  subst hφ
  simp [arrow]

end SatakeTheory.SheafColours

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱]

section

variable {B : Prestack k} [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (K : SheafColours P (colourPullbacks hm)
    (labelledSpreads X B) (firstLabels X B) (secondLabels X B)) (V : 𝒱ᵒᵖ ⥤ sheafColours B)

theorem isHomLift_pointColours_map {p p' : 𝒱ᵒᵖ} (f : p ⟶ p') :
    P.IsHomLift (𝟙 (NewLabels.colour.obj ⟨0, Fin.elim0⟩)) ((pointColours V K).map f) :=
  K.isHomLift_map _

theorem isHomLift_pointColoursWith_map (E : sheafColours (point k)) {p p' : 𝒱ᵒᵖ} (f : p ⟶ p') :
    P.IsHomLift (𝟙 (NewLabels.colour.obj ⟨0, Fin.elim0⟩)) ((pointColoursWith V K E).map f) :=
  K.isHomLift_map _

variable [MonoidalCategory 𝒱] {a b : LabelWord x 𝒱}

/-- Maps of words lie over the maps of their labels, also on colours with a factor. -/
theorem isHomLift_coloursWith [BraidedCategory 𝒱] [V.Braided] (E : sheafColours (point k))
    (i : a ⟶ b) : P.IsHomLift (NewLabels.colour.map ((forgetMarks 0).map (Hom.labels 0 i)))
      ((coloursWith V K E).map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath)) := by
  rw [coloursWith_toPath]
  exact isHomLift_overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl
    (mapWithFactor E (Hom.colourMap i))

variable [V.Monoidal]

omit [SSet.Quasicategory (DGAlgebra k)] in
/-- Maps of words restrict their values to equal labels first. -/
private theorem Hom.exists_comp_mapValues_eq (i : a.Hom b) :
    ∃ (g : (colourPullback (i.spread B)).obj (b.colour V) ⟶
        b.valuesAt V fun j => entryValue X B ⟨i.labelMap j⟩) (m : _ ⟶ a.colour V),
      IsIso g ∧ g ≫ m = i.colourMap :=
  ⟨inv (pullProduct (i.spread_entryValue 0) (fun j => i.spread_entryValue j.succ) _ _),
    (i.mapValues (V := V) fun j => entryValue X B (⟨j⟩ : Labels.{u} a.length) :),
    inferInstance, rfl⟩

/-- **Maps of words restrict their colours** to equal labels, and then they are maps of sheaves. -/
theorem exists_comp_eq_colours_map (i : a ⟶ b) :
    ∃ (r : (colours K V).obj (op (b : Paths (LabelWord x 𝒱))) ⟶
        (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
          (b.valuesAt V fun j => entryValue X B ⟨Hom.labelMap i j⟩))
      (f : _ ⟶ (colours K V).obj (op (a : Paths (LabelWord x 𝒱)))),
      P.IsStronglyCocartesian (NewLabels.colour.map ((forgetMarks 0).map (Hom.labels 0 i))) r ∧
        P.IsHomLift (𝟙 (NewLabels.colour.obj ((forgetMarks 0).obj (a.labelSet 0)))) f ∧
          r ≫ f = (colours K V).map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath) := by
  obtain ⟨g, m, hg, h⟩ := Hom.exists_comp_mapValues_eq V i
  rw [colours_toPath]
  unfold overSpread
  exact K.exists_comp_eq_arrow _ rfl hg h

end

variable [MonoidalCategory 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [BraidedCategory 𝒱] {Q : Type (u + 1)}
  [Category.{u} Q] {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {B₁ B₂ : Prestack k}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁} [V₁.Braided] {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂}
  [V₂.Braided] {E : sheafColours (point k)}
  (hO : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts)

include hO H₁ H₂ hP

private theorem commutes_colours_map {a b : (Paths (LabelWord x 𝒱))ᵒᵖ} (i : b ⟶ a)
    {d : ColourComparison R₁ R₂ ((colours K₁ V₁).obj a) ((coloursWith V₂ K₂ E).obj a)}
    {κ : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (totals.obj a))
      ((pointColoursWith V₂ K₂ E).obj (totals.obj a))}
    (hd : d.Commutes κ (a.unop.toTotal V₁ K₁) (a.unop.toTotalWith V₂ K₂ E))
    {c : ColourComparison R₁ R₂ ((colours K₁ V₁).obj b) ((coloursWith V₂ K₂ E).obj b)}
    {κ' : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (totals.obj b))
      ((pointColoursWith V₂ K₂ E).obj (totals.obj b))}
    (hc : c.Commutes κ' (b.unop.toTotal V₁ K₁) (b.unop.toTotalWith V₂ K₂ E))
    (hκ : κ'.Commutes κ ((pointColours V₁ K₁).map (totals.map i))
      ((pointColoursWith V₂ K₂ E).map (totals.map i))) {C : FactorisationOperad.{u + 1}}
    {s : C ⟶ NewLabels.colour.obj ((forgetMarks 0).obj (a.unop.labelSet 0))}
    (hs : ∀ i, s.index i = some (0 : Fin 1)) {M : 𝒳₁} {r : (colours K₁ V₁).obj b ⟶ M}
    {f : M ⟶ (colours K₁ V₁).obj a} (hr : P₁.IsStronglyCocartesian s r)
    (hf : P₁.IsHomLift (𝟙 (NewLabels.colour.obj ((forgetMarks 0).obj (a.unop.labelSet 0)))) f)
    (e : r ≫ f = (colours K₁ V₁).map i) (hi : P₂.IsHomLift s ((coloursWith V₂ K₂ E).map i))
    {S₁ : 𝒳₁} {t₁ : M ⟶ S₁}
    (ht₁ : P₁.IsStronglyCocartesian (NewLabels.colour.map a.unop.allLabels) t₁)
    (hA : ∀ {d d' : ColourComparison R₁ R₂ M ((coloursWith V₂ K₂ E).obj a)}
      {e : ColourComparison R₁ R₂ S₁ _}, d.Commutes e t₁ (a.unop.toTotalWith V₂ K₂ E) →
        d'.Commutes e t₁ (a.unop.toTotalWith V₂ K₂ E) → d = d') :
    c.Commutes d ((colours K₁ V₁).map i) ((coloursWith V₂ K₂ E).map i) := by
  have h : c.Commutes κ _ _ := ColourComparison.Commutes.of_eq_comp hc hκ
    (b.unop.isStronglyCocartesian_toTotal V₁ K₁).toIsHomLift
    (b.unop.isStronglyCocartesian_toTotalWith V₂ K₂ E).toIsHomLift
    (isHomLift_pointColours_map K₁ V₁ (totals.map i))
    (isHomLift_pointColoursWith_map K₂ V₂ E (totals.map i)) (fun (i : Fin 1) => rfl)
    (colours_map_comp_toTotal V₁ K₁ i) (coloursWith_map_comp_toTotalWith V₂ K₂ E i)
  intro _ _
  exact ColourComparison.commutes_of_restriction hO H₁ H₂ hP hs a.unop.allLabels hr hf e hi
    (a.unop.isStronglyCocartesian_toTotal V₁ K₁).toIsHomLift
    (a.unop.isStronglyCocartesian_toTotalWith V₂ K₂ E).toIsHomLift ht₁ hd h hA

/-- **Comparisons of the colours of words commute with a map of words** if those of the products of
their labels do, and if comparisons are determined where all labels are equal. -/
theorem commutes_colours_toPath {a b : LabelWord x 𝒱} (i : a ⟶ b) {d : ColourComparison R₁ R₂
      ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
      ((coloursWith V₂ K₂ E).obj (op (a : Paths (LabelWord x 𝒱))))}
    {κ : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj a.total)
      ((pointColoursWith V₂ K₂ E).obj a.total)}
    (hd : d.Commutes κ (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ E))
    {c : ColourComparison R₁ R₂ ((colours K₁ V₁).obj (op (b : Paths (LabelWord x 𝒱))))
      ((coloursWith V₂ K₂ E).obj (op (b : Paths (LabelWord x 𝒱))))}
    {κ' : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj b.total)
      ((pointColoursWith V₂ K₂ E).obj b.total)}
    (hc : c.Commutes κ' (b.toTotal V₁ K₁) (b.toTotalWith V₂ K₂ E))
    (hκ : κ'.Commutes κ
      ((pointColours V₁ K₁).map (totals.map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath)))
      ((pointColoursWith V₂ K₂ E).map
        (totals.map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath))))
    (hA : ∀ {d d' : ColourComparison R₁ R₂ ((K₁.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
          (b.valuesAt V₁ fun j => entryValue X B₁ ⟨Hom.labelMap i j⟩))
        ((coloursWith V₂ K₂ E).obj (op (a : Paths (LabelWord x 𝒱))))} {S₁ t₁}
      (_ : P₁.IsStronglyCocartesian (NewLabels.colour.map a.allLabels) t₁)
      {e : ColourComparison R₁ R₂ S₁ _}, d.Commutes e t₁ (a.toTotalWith V₂ K₂ E) →
        d'.Commutes e t₁ (a.toTotalWith V₂ K₂ E) → d = d') :
    c.Commutes d ((colours K₁ V₁).map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath))
      ((coloursWith V₂ K₂ E).map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath)) := by
  obtain ⟨r, f, hr, hf, e⟩ := exists_comp_eq_colours_map K₁ V₁ i
  intro _ _
  exact commutes_colours_map (V₁ := V₁) (V₂ := V₂) (K₁ := K₁) (K₂ := K₂) (E := E)
    (a := op (a : Paths (LabelWord x 𝒱))) (b := op (b : Paths (LabelWord x 𝒱))) hO H₁ H₂ hP
    (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath) (d := d) hd (c := c) hc hκ
    (fun (i : Fin 1) => rfl) hr hf e (isHomLift_coloursWith K₂ V₂ E i)
    (K₁.isStronglyCocartesian_restrict _ _) (hA (K₁.isStronglyCocartesian_restrict _ _))

end MainEquivalence.LabelWord

end
