import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedActions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordModules

/-!
# Comparisons of the values of words

Words of labels act on modules of two families.  The colours of the words are compared, where those
of the second family have factors from the point, and so are the modules.  Then the values of the
words are compared, naturally in words and modules, and with a further label that acts first.

## Main definitions and results

* `MainEquivalence.LabelWord.ComparedValues`: comparisons of the values of words.
* `MainEquivalence.LabelWord.exists_comparedValues`: they exist.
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
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal] {m : ℕ} {Q : Type (u + 1)}
  [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ 𝒞₁ 𝒞₂ : Type*} [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂] [Category* 𝒴₂]
  [Category* 𝒞₁] [Category* 𝒞₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {R₁ : ImagedReadings hlift hfac (P₁' ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂' ⋙ PlainOperator.toHecke)} {z₁ : ColoursAlone P₁ P₁' c₁}
  {z₂ : ColoursAlone P₂ P₂' c₂} {B₁ B₂ : Prestack k}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁} [V₁.Braided] {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂}
  [V₂.Braided] {𝒟 : ℕ → LabelWord x 𝒱 → Prop}
  (κ : ComparedWords (z₁.readings R₁) (z₂.readings R₂) K₁ K₂ V₁ V₂ J 𝒟 U m)
  {M₁ : 𝒞₁ ⥤ 𝒴₁} {W₁ : 𝒞₁ ⥤ 𝒞₁} {M₂ : 𝒞₂ ⥤ 𝒴₂} {W₂ : 𝒞₂ ⥤ 𝒞₂}
  (A₁ : ActingWords P₁' c₁ K₁ x V₁ U M₁ W₁) {A₂ : ActingWords P₂' c₂ K₂ x V₂ U M₂ W₂}
  {L : ℕ → 𝒞₂ ⥤ 𝒴₂} (B : A₂.ValuesWith J m L) {F : ℕ → 𝒞₂ ⥤ 𝒞₁}
  (ε : ∀ w T, Comparison R₁ R₂ moduleOutputs (M₁.obj ((F w).obj T)) ((L w).obj T))
  (τ : ∀ w, F (w + m) ⋙ W₁ ⟶ W₂ ⋙ F w)

/-- **Comparisons of the values of words**, for the words `a` with `𝒟 w a`.  They are given by those
of the colours and of the modules, and commute with all maps. -/
structure ComparedValues where
  /-- The comparison of the values of a word. -/
  app {w : ℕ} {a : LabelWord x 𝒱} (_ : 𝒟 w a) (T : 𝒞₂) : Comparison R₁ R₂ moduleOutputs
    (A₁.value.obj (op (a : Paths (LabelWord x 𝒱)), (F w).obj T))
      (A₂.value.obj (op (a : Paths (LabelWord x 𝒱)), T))
  compares {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a) (T : 𝒞₂) {h₁ h₂} :
    ColourValues.ComparesAt (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
      (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) A₁.colourValues (B.value w) (op a)
        ((F w).obj T) T ((κ.word h).alone h₁ h₂) (ε w T) (app h T)
  naturality {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a) {S T : 𝒞₂} (f : S ⟶ T) :
    (app h S).Commutes (app h T) ((atWord 𝒞₁ a ⋙ A₁.value).map ((F w).map f))
      ((atWord 𝒞₂ a ⋙ A₂.value).map f)
  map_app {w : ℕ} {a b : LabelWord x 𝒱} (h : 𝒟 w a) (h' : 𝒟 w b) (i : a.Hom b) (T : 𝒞₂) :
    (app h' T).Commutes (app h T)
      (A₁.value.map ((BundleRead.atWordMap 𝒞₁ i).app ((F w).obj T)))
        (A₂.value.map ((BundleRead.atWordMap 𝒞₂ i).app T))
  step_app {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a) (h' : 𝒟 (w + m) ((mul U).obj a)) (T : 𝒞₂) :
    (app h' T).Commutes (app h (W₂.obj T)) ((A₁.step a).inv.app ((F (w + m)).obj T) ≫
      (atWord 𝒞₁ a ⋙ A₁.value).map ((τ w).app T)) ((A₂.step a).inv.app T)

variable {κ A₁ B ε} (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂) (hc₁ : IsColouring P₁ P₁' c₁)
  (hc₂ : IsColouring P₂ P₂' c₂)
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), LanglandsTheory.IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (hR₁ : (z₁.readings R₁).IsRead) (hR₂ : (z₂.readings R₂).IsRead)
  (H : ComparesValues R₁ R₂ moduleOutputs z₁ z₂ fun T => ∃ s, T = PlainOperator.moduleObject s)

include hP₁ hP₂ hc₁ hE hR₁ hR₂ H

set_option maxHeartbeats 400000 in -- the colours of words are compared
/-- The comparisons of the values are compatible with a further label that acts first. -/
private theorem commutes_step {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a)
    (h' : 𝒟 (w + m) ((mul U).obj a)) {S : 𝒞₁} {T : 𝒞₂}
    {d : Comparison R₁ R₂ moduleOutputs (M₁.obj S) ((L (w + m)).obj T)}
    {ν : Comparison R₁ R₂ moduleOutputs (M₁.obj (W₁.obj S)) ((L w).obj (W₂.obj T))}
    {δ : Comparison R₁ R₂ moduleOutputs (A₁.value.obj (op (a : Paths (LabelWord x 𝒱)), W₁.obj S))
      (A₂.value.obj (op (a : Paths (LabelWord x 𝒱)), W₂.obj T))}
    {δ' : Comparison R₁ R₂ moduleOutputs
      (A₁.value.obj (op ((mul U).obj a : Paths (LabelWord x 𝒱)), S))
      (A₂.value.obj (op ((mul U).obj a : Paths (LabelWord x 𝒱)), T))} {h₁ h₁' h₂ h₂' h₃ h₃'}
    (hν : (A₁.labelValues.restrict (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂)).Compares
      ((B.label w).restrict (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂)) (S, T) (κ.label.alone h₁ h₁') d ν)
    (hδ : ColourValues.ComparesAt (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
      (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) A₁.colourValues (B.value w) (op a)
        (W₁.obj S) (W₂.obj T) ((κ.word h).alone h₂ h₂') ν δ)
    (hδ' : ColourValues.ComparesAt (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
      (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) A₁.colourValues (B.value (w + m))
        (op ((mul U).obj a)) S T ((κ.word h').alone h₃ h₃') d δ') :
    δ.Commutes δ' ((A₁.step a).hom.app S) ((A₂.step a).hom.app T) :=
  SheafColours.ActInTurn.commutes H hP₁ hP₂ hc₁ hE hR₁ hR₂ (K₁ := K₁) (K₂ := K₂)
    (I := a.labelSet 1) (B₁ := a.colour V₁) (C₁ := ((mul U).obj a).colour V₁)
    (B₂ := withFactor (J.obj ⟨w⟩) (a.colour V₂))
    (C₂ := withFactor (J.obj ⟨w + m⟩) (((mul U).obj a).colour V₂)) (e₁ := joinedColour V₁ U a)
    (e₂ := joinedColourWith V₂ U a (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩)) (a := κ.label)
    (b := κ.word h) (c := κ.word (w := w + m) (a := (mul U).obj a) h')
    (κ.step (w := w) (a := a) h h') (A₁.isWordStep a).actInTurn (B.actsFirst w a)
    ((A₁.isWordStep a).isHomLift S) ((A₂.isWordStep a).isHomLift T) ⟨_, rfl⟩ (h₂ := h₂)
    (h₂' := h₂') (h₃ := h₃) (h₃' := h₃') hν (hδ :) (hδ' :)

include hc₂ in
/-- **The values of words are compared** if maps to the modules `F w` are comparisons with `L w`. -/
theorem exists_comparedValues
    (hM₁ : ∀ {S T : 𝒞₁} (f : S ⟶ T), P₁'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (M₁.map f))
    (hL : ∀ w {S T : 𝒞₂} (f : S ⟶ T),
      P₂'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) ((L w).map f))
    (hε : ∀ w {S T : 𝒞₂} (f : S ⟶ T),
      (ε w S).Commutes (ε w T) (M₁.map ((F w).map f)) ((L w).map f))
    (hu : ∀ w {S : 𝒞₁} {T : 𝒞₂} (d : Comparison R₁ R₂ moduleOutputs (M₁.obj S) ((L w).obj T)),
      ∃! f : S ⟶ (F w).obj T, d.Commutes (ε w T) (M₁.map f) (𝟙 _)) :
    ∃ τ : ∀ w, F (w + m) ⋙ W₁ ⟶ W₂ ⋙ F w, Nonempty (ComparedValues κ A₁ B ε τ) := by
  have ho (s : ℕ) : ∃ s', PlainOperator.moduleObject.{u + 1} s = PlainOperator.moduleObject s' :=
    ⟨s, rfl⟩
  -- the values of the further label
  choose ν hν hν' using fun w => ColourValues.exists_constantComparisons H hc₁ hc₂ A₁.labelValues
    (B.label w) (ho 1) (κ.label.alone (X := ⟨LanglandsTheory.RanTuples.wholeObj 0, 1⟩)
      (K₁.obj_colour _) (K₂.obj_colour _)) (F := F (w + m)) (hε (w + m))
  choose τ hτ using fun w => H.exists_natTrans hc₁ (ho 1) hM₁ (hL w) (hu w) (hε w)
    (G := F (w + m) ⋙ W₁) (W := W₂) (ν := ν w) (hν' w)
  -- the values of the words
  have key {w : ℕ} {a : LabelWord x 𝒱} (h : 𝒟 w a) {S : 𝒞₁} {T : 𝒞₂}
      (d : Comparison R₁ R₂ moduleOutputs (M₁.obj S) ((L w).obj T)) :=
    (ColourValues.existsUnique_comparesAt H (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
      (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) (v₁ := A₁.colourValues)
      (v₂ := B.value w) (a := op a) (S := S) (T := T)
      (κ := (κ.word h).alone (X := (NewLabels.besideMarked 1).obj (a.labelSet 1))
        (K₁.obj_colour _) (K₂.obj_colour _)) (d := d) (ho (a.length + 1))).exists
  choose δ hδ using fun {w a} (h : 𝒟 w a) T => key h (ε w T)
  refine ⟨τ, ⟨⟨δ, fun h T => hδ h T, fun {w a} h {S T} f => ?_, fun {w a b} h h' i T => ?_,
    fun {w a} h h' T => ?_⟩⟩⟩
  · exact ColourValues.ComparesAt.commutes_map H (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
      (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) hc₁ hc₂ (ho (a.length + 1)) (hδ h S)
        (hδ h T) (hε w f)
  · refine ColourValues.ComparesAt.commutes H (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
      (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) hc₁ hc₂ (ho (a.length + 1)) (hδ h' T)
      (hδ h T) (i := Quiver.Hom.op (V := Paths _) (Quiver.Hom.toPath (V := LabelWord x 𝒱) i))
      (f := 𝟙 _) (g := 𝟙 _) (e₁ := (A₁.colourValues.colourMap hc₁
        ((BundleRead.atWordMap 𝒞₁ i).app ((F w).obj T))).isHomLift)
      (e₂ := ((B.value w).colourMap hc₂ ((BundleRead.atWordMap 𝒞₂ i).app T)).isHomLift)
      (ColourComparison.Commutes.alone (fun {_ _} => κ.commutes h h' i) _ _ _ _ _ _ _) ?_
    rw [M₁.map_id, (L w).map_id]
    exact (ε w T).commutes_id
  · obtain ⟨ε', hε'⟩ := key h (ν w T)
    refine H.commutes_inv_comp hc₁ (ho (a.length + 1))
      (i := (A₁.step a).app ((F (w + m)).obj T)) (j := (A₂.step a).app T)
      ((A₁.isWordStep a).isHomLift _) ((A₂.isWordStep a).isHomLift T)
      (commutes_step hP₁ hP₂ hc₁ hE hR₁ hR₂ H h h' (hν w T) hε' (hδ h' T))
      (CategoryTheory.Functor.map_id (atWord 𝒞₂ a ⋙ A₂.value) _)
      (ColourValues.ComparesAt.commutes_map H (𝒲 := (Paths (LabelWord x 𝒱))ᵒᵖ)
        (α := Functor.whiskerLeft (labelSets 1) (actMarked 1)) hc₁ hc₂ (ho (a.length + 1)) hε'
          (hδ h (W₂.obj T)) ?_)
    rw [(L w).map_id]
    exact hτ w T

end MainEquivalence.LabelWord

end
