import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PairedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordRestrictions

/-!
# Comparisons of the colours of words from those of labels

Comparisons of the colours of labels give comparisons of the colours of words, if these extend from
equal labels and are determined there.  They commute with maps of words and with further labels.

## Main results

* `MainEquivalence.LabelWord.commutes_join`: comparisons of words commute with further labels.
* `MainEquivalence.LabelWord.exists_comparedWords`: the comparisons of the colours of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

open LanglandsTheory (IsNodeBijective)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks withFirst keepLabels keepFurther allMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section

variable {B : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)) (V : 𝒱ᵒᵖ ⥤ sheafColours B) (a : LabelWord x 𝒱)

theorem colours_obj [V.Monoidal] : (colours K V).obj (op (a : Paths (LabelWord x 𝒱))) =
    (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V) :=
  rfl

theorem coloursWith_obj [BraidedCategory 𝒱] [V.Braided] (E : sheafColours (point k)) :
    (coloursWith V K E).obj (op (a : Paths (LabelWord x 𝒱))) =
      (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (withFactor E (a.colour V)) :=
  rfl

end

variable [BraidedCategory 𝒱] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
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
  [V₂.Braided] {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]

/-- Comparisons of the colours of labels commute with products and a further map of labels. -/
private theorem ComparedLabels.step_comp {𝒢 : ℕ → 𝒱 → Prop} {U : 𝒱} {m : ℕ} {hU : 𝒢 m U}
    (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU) {w : ℕ} {p p' : 𝒱} (h : 𝒢 w p)
    (h' : 𝒢 (w + m) (U ⊗ p)) (h'' : 𝒢 (w + m) p') (f : p' ⟶ U ⊗ p) {T₁ a₁ b₁}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {T₂ a₂ b₂}
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₂)
    {c : ColourComparison R₁ R₂ T₁ T₂} (hc : c.Commutes (κ.label hU) a₁ a₂)
    (hc' : c.Commutes (κ.label h) b₁ b₂) :
    c.Commutes (κ.label h'') (K₁.join (joinedPoint V₁ U p) ha₁ hb₁ ≫ (pointColours V₁ K₁).map f.op)
      (K₂.join (joinedPointWith V₂ U p (E'' := J.obj ⟨w + m⟩) (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩)) ha₂
        hb₂ ≫ (pointColoursWith V₂ K₂ (J.obj ⟨w + m⟩)).map f.op) := by
  intro _ _
  exact ColourComparison.Commutes.comp (κ.step h h' ha₁ hb₁ ha₂ hb₂ hc hc') (κ.commutes h'' h' f)
    (K₁.isStronglyCocartesian_join (joinedPoint V₁ U p) ha₁ hb₁).toIsHomLift
    (K₂.isStronglyCocartesian_join (joinedPointWith V₂ U p _) ha₂ hb₂).toIsHomLift
    (isHomLift_pointColours_map K₁ V₁ _) (isHomLift_pointColoursWith_map K₂ V₂ _ _)
    fun (i : Fin 1) => rfl

variable (hO : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂)

include hO H₁ H₂ hP hP₁ hP₂

/-- **Comparisons of the colours of words commute with a further label** if those of the products of
their labels do, and if comparisons are determined where all labels are equal. -/
theorem commutes_join {a : LabelWord x 𝒱} {U : 𝒱} {E E' E'' : sheafColours (point k)}
    (m : E' ⊗ E ≅ E'')
    -- comparisons of labels
    {u : ColourComparison R₁ R₂ ((K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁ U))
      ((K₂.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V₂ U)))}
    {κ : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj a.total)
      ((pointColoursWith V₂ K₂ E').obj a.total)}
    {μ : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj ((mul U).obj a).total)
      ((pointColoursWith V₂ K₂ E'').obj ((mul U).obj a).total)}
    (hμ : ∀ {S₁ x₁ y₁}
      (hx₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) x₁)
      (hy₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) y₁)
      {S₂ x₂ y₂}
      (hx₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) x₂)
      (hy₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) y₂)
      {c : ColourComparison R₁ R₂ S₁ S₂}, c.Commutes u x₁ x₂ → c.Commutes κ y₁ y₂ →
        c.Commutes μ (K₁.join (joinedPoint V₁ U a.total.unop) hx₁ hy₁ ≫
            (pointColours V₁ K₁).map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ))
          (K₂.join (joinedPointWith V₂ U a.total.unop m) hx₂ hy₂ ≫
            (pointColoursWith V₂ K₂ E'').map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ)))
    -- comparisons of words
    {d : ColourComparison R₁ R₂ ((K₁.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V₁))
      ((K₂.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (withFactor E' (a.colour V₂)))}
    (hd : d.Commutes κ (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ E')) {d' : ColourComparison R₁ R₂
      ((K₁.colour ((forgetMarks 0).obj (((mul U).obj a).labelSet 0))).obj
        (((mul U).obj a).colour V₁))
      ((K₂.colour ((forgetMarks 0).obj (((mul U).obj a).labelSet 0))).obj
        (withFactor E'' (((mul U).obj a).colour V₂)))}
    (hd' : d'.Commutes μ (((mul U).obj a).toTotal V₁ K₁) (((mul U).obj a).toTotalWith V₂ K₂ E''))
    (hA : ∀ {c d : ColourComparison R₁ R₂
        ((K₁.colour ((forgetMarks 0).obj (((mul U).obj a).labelSet 0))).obj
          (((mul U).obj a).colour V₁))
        ((K₂.colour ((forgetMarks 0).obj (((mul U).obj a).labelSet 0))).obj
          (withFactor E'' (((mul U).obj a).colour V₂)))}
      {e : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj ((mul U).obj a).total)
        ((pointColoursWith V₂ K₂ E'').obj ((mul U).obj a).total)},
      c.Commutes e (((mul U).obj a).toTotal V₁ K₁) (((mul U).obj a).toTotalWith V₂ K₂ E'') →
        d.Commutes e (((mul U).obj a).toTotal V₁ K₁) (((mul U).obj a).toTotalWith V₂ K₂ E'') →
          c = d)
    -- the pair
    {T₁ : 𝒳₁} {a₁ : T₁ ⟶ (K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁ U)}
    {b₁ : T₁ ⟶ (K₁.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V₁)}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₁)
    {T₂ : 𝒳₂} {a₂ : T₂ ⟶ (K₂.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V₂ U))}
    {b₂ : T₂ ⟶ (K₂.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (withFactor E' (a.colour V₂))}
    (ha₂ : P₂.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (a.labelSet 1))) a₂)
    (hb₂ : P₂.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (a.labelSet 1))) b₂)
    {c : ColourComparison R₁ R₂ T₁ T₂} (hc : c.Commutes u a₁ a₂) (hc' : c.Commutes d b₁ b₂) :
    c.Commutes d' (K₁.join (joinedColour V₁ U a) ha₁ hb₁)
      (K₂.join (joinedColourWith V₂ U a m) ha₂ hb₂) := by
  have hj (Q : NewLabels.{u + 1} 1) (i : Fin 2) :
      ((NewLabels.joinMarked 0).app Q).index i = some (0 : Fin 1) := index_joinMarked Q i
  intro _ _
  refine ColourComparison.commutes_of_pair hO H₁ H₂ hP₁ hP₂ a.allLabels ha₁ hb₁ ha₂ hb₂
    (a.isStronglyCocartesian_toTotal V₁ K₁).toIsHomLift
    (a.isStronglyCocartesian_toTotalWith V₂ K₂ E').toIsHomLift hc hc' hd hP
    ((mul U).obj a).allLabels (v := (NewLabels.joinMarked 0).app (a.labelSet 1)) (hj _)
    (j₁ := K₁.join (joinedColour V₁ U a) ha₁ hb₁) (K₁.isStronglyCocartesian_join _ ha₁ hb₁)
    (j₂ := K₂.join (joinedColourWith V₂ U a m) ha₂ hb₂)
    (K₂.isStronglyCocartesian_join _ ha₂ hb₂).toIsHomLift (q₁ := ((mul U).obj a).toTotal V₁ K₁)
    (q₂ := ((mul U).obj a).toTotalWith V₂ K₂ E'')
    (((mul U).obj a).isStronglyCocartesian_toTotal V₁ K₁)
    (((mul U).obj a).isStronglyCocartesian_toTotalWith V₂ K₂ E'').toIsHomLift (e := d') (μ := μ) hd'
    (v' := (NewLabels.joinMarked 0).app (allMarked 0)) (hj _) ?_ hA
  intro S₁ S₂ x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ r₁ r₂ k₁ k₁' k₂ k₂' e he he'
  have hz₁ := (K₁.isStronglyCocartesian_join (joinedPoint V₁ U a.total.unop) hx₁ hy₁).toIsHomLift
  have hz₂ := (K₂.isStronglyCocartesian_join (joinedPointWith V₂ U a.total.unop m) hx₂
    hy₂).toIsHomLift
  have hp₁ := isHomLift_pointColours_map K₁ V₁ (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ)
  have hp₂ := isHomLift_pointColoursWith_map K₂ V₂ E'' (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ)
  exact ⟨_, _, hz₁.comp_right_id hp₁, hz₂.comp_right_id hp₂, hμ hx₁ hy₁ hx₂ hy₂ he he',
    join_comp_toTotal V₁ K₁ U a ha₁ hb₁ hx₁ hy₁ k₁ k₁',
    join_comp_toTotalWith V₂ K₂ U a m ha₂ hb₂ hx₂ hy₂ k₂ k₂'⟩

/-- **Comparisons of the colours of labels give comparisons of the colours of words**, if these
extend from equal labels, with a property `𝒥`, and are determined there. -/
theorem exists_comparedWords {𝒢 : ℕ → 𝒱 → Prop} {U : 𝒱} {m : ℕ} {hU : 𝒢 m U}
    (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU)
    (h𝒢 : ∀ {w p}, 𝒢 w p → 𝒢 (w + m) (U ⊗ p)) {𝒟 : ℕ → LabelWord x 𝒱 → Prop}
    (h𝒟 : ∀ {w a}, 𝒟 w a → 𝒢 w a.total.unop)
    {𝒥 : ∀ {w : ℕ} {a : LabelWord x 𝒱}, ColourComparison R₁ R₂
      ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
      ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱)))) → Prop}
    (hE : ∀ {w a} (h : 𝒟 w a), ∃ c, 𝒥 c ∧
      c.Commutes (κ.label (h𝒟 h)) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)))
    (hA : ∀ {w : ℕ} {a b : LabelWord x 𝒱} (_ : 𝒟 w a) (_ : 𝒟 w b)
      (r : Fin (b.length + 1) → Fin (a.length + 1)) {c d : ColourComparison R₁ R₂
        ((K₁.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
          (b.valuesAt V₁ fun j => entryValue X B₁ ⟨r j⟩))
        ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱))))} {S₁ t₁}
      (_ : P₁.IsStronglyCocartesian (NewLabels.colour.map a.allLabels) t₁)
      {e : ColourComparison R₁ R₂ S₁ _} (_ : c.Commutes e t₁ (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)))
      (_ : d.Commutes e t₁ (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩))), c = d) :
    ∃ κ' : ComparedWords R₁ R₂ K₁ K₂ V₁ V₂ J 𝒟 U m, κ'.label = κ.label hU ∧
      ∀ {w a} (h : 𝒟 w a), 𝒥 (κ'.word h) := by
  choose c hc hc' using @hE
  refine ⟨⟨fun h => c h, κ.label hU, ?_, ?_⟩, rfl, fun h => hc h⟩
  · intro w a b h h' i _ _
    exact commutes_colours_toPath hO H₁ H₂ hP i (hc' h) (hc' h') (κ.commutes (h𝒟 h) (h𝒟 h')
      (totals.map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath)).unop)
        (hA h h' (Hom.labelMap i))
  · intro w a h h' T₁ a₁ b₁ ha₁ hb₁ T₂ a₂ b₂ ha₂ hb₂ e he he'
    clear hc
    dsimp only [colours_obj, coloursWith_obj] at c hc' hA he' b₁ b₂ hb₁ hb₂ ⊢
    intro _ _
    exact commutes_join hO H₁ H₂ hP hP₁ hP₂ (E'' := J.obj ⟨w + m⟩) (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩)
      (u := κ.label hU) (κ := κ.label (h𝒟 h)) (μ := κ.label (h𝒟 h'))
      (fun hx₁ hy₁ _ _ _ hx₂ hy₂ _ k k' => κ.step_comp (h𝒟 h) (h𝒢 (h𝒟 h)) (h𝒟 h')
        (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ).unop hx₁ hy₁ hx₂ hy₂ k k') (d := c h) (hc' h) (d' := c h')
      (hc' h') (hA h' h' id (((mul U).obj a).isStronglyCocartesian_toTotal V₁ K₁)) ha₁ hb₁ ha₂ hb₂
      he he'

end MainEquivalence.LabelWord

end
