import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparisonsAfterProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FurtherLabels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairOperations

/-!
# Comparisons of words with irreducible labels

The colours of labels at one point are compared in two families.  The products of these comparisons
with further ones, for irreducible labels, are of the same kind.  Then words with irreducible labels
have comparisons that restrict to that of the product of their labels: a word with a further label
has the product of the comparisons of the word and of the label.

## Main results

* `MainEquivalence.LabelWord.consInduction`: words have a first label.
* `MainEquivalence.LabelWord.ComparedLabels.exists_cons`: words with a further label.
* `MainEquivalence.LabelWord.ComparedLabels.exists_word`: words with irreducible labels.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement

namespace SatakeTheory

open NewLabels

/-- Pairs of colours map to the pairs where the second colour is followed by an arrow. -/
theorem SplitsColours.exists_hom_pair {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}}
    (hP : SplitsColours P) {J Q Q' : NewLabels.{u} 0} {T T' A B B' : 𝒳} {a : T ⟶ A} {b : T ⟶ B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b) {a' : T' ⟶ A} {b' : T' ⟶ B'}
    (ha' : P.IsStronglyCocartesian (keepLabels.app (J, Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (J, Q')) b') {s : Q ⟶ Q'} {f : B ⟶ B'}
    (hf : P.IsHomLift (colour.map s) f) : ∃ l : T ⟶ T', P.IsHomLift ((NewLabels.besideColour ⋙
      LabelledOperator.colours).map (X := (J, Q)) (Y := (J, Q')) (𝟙 J, s)) l ∧
        l ≫ a' = a ∧ l ≫ b' = b ≫ f := by
  let g : ((J, Q) : NewLabels.{u} 0 × NewLabels.{u} 0) ⟶ (J, Q') := (𝟙 J, s)
  have e₁ : (NewLabels.besideColour ⋙ LabelledOperator.colours).map g ≫ keepLabels.app (J, Q') =
      keepLabels.app (J, Q) := (keepLabels.naturality g).trans
    ((congrArg (keepLabels.app (J, Q) ≫ ·) (colour.map_id J)).trans (Category.comp_id _))
  have e₂ := keepFurther.naturality g
  have h₂ := hb.toIsHomLift
  have h₃ : P.IsHomLift (keepFurther.app (J, Q) ≫ colour.map s) (b ≫ f) := inferInstance
  obtain ⟨l, ⟨hl, h, h'⟩, -⟩ := hP.existsUnique ha' hb'
    ((NewLabels.besideColour ⋙ LabelledOperator.colours).map g)
      ((congrArg (P.IsHomLift · a) e₁).mpr ha.toIsHomLift)
        ((congrArg (P.IsHomLift · (b ≫ f)) e₂).mpr h₃)
  exact ⟨l, hl, h, h'⟩

end SatakeTheory

namespace MainEquivalence.LabelWord

open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral MonoidalCategory
  Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence InfinityCat
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory (IsNodeBijective keepFirst)
open NewLabels (keepLabels keepFurther allMarked joinMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*}

/-- A word with one label has that one for all. -/
theorem map_allLabels_single {U : 𝒱} {W : Fin 0 → 𝒱} {D} : NewLabels.colour.map
    (allLabels (x := x) ⟨0, (U, W), D⟩) = 𝟙 (heckeObject.{u + 1} 0).points :=
  (congrArg NewLabels.colour.map (NewLabels.Hom.ext (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))).trans (NewLabels.colour.map_id ⟨0, Fin.elim0⟩)

/-- **Words have a first label**, and there are further ones or not. -/
theorem consInduction {motive : LabelWord x 𝒱 → Prop} (nil : ∀ U W D, motive ⟨0, (U, W), D⟩)
    (cons : ∀ U a D, motive a → motive (cons U a D)) (a : LabelWord x 𝒱) : motive a := by
  obtain ⟨n, ⟨U, W⟩, D⟩ := a
  induction n generalizing U with
  | zero => exact nil U W D
  | succ n ih =>
    rw [← Fin.cons_self_tail W]
    exact cons U ⟨n, (W 0, Fin.tail W), 𝟙_ _⟩ D (ih _ _ _)

variable [Category* 𝒱] [MonoidalCategory 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [BraidedCategory 𝒱]

section Single

variable {B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided] {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (K : SheafColours P (colourPullbacks hm)
    (labelledSpreads X B) (firstLabels X B) (secondLabels X B)) {U : 𝒱} {W : Fin 0 → 𝒱} {D}

theorem isStronglyCocartesian_toTotal_single : P.IsStronglyCocartesian
    (𝟙 (heckeObject.{u + 1} 0).points) (toTotal (x := x) V K ⟨0, (U, W), D⟩) :=
  (congrArg (P.IsStronglyCocartesian · _) map_allLabels_single).mp
    (isStronglyCocartesian_toTotal V K _)

theorem isStronglyCocartesian_toTotalWith_single (E) : P.IsStronglyCocartesian
    (𝟙 (heckeObject.{u + 1} 0).points) (toTotalWith (x := x) V K E ⟨0, (U, W), D⟩) :=
  (congrArg (P.IsStronglyCocartesian · _) map_allLabels_single).mp
    (isStronglyCocartesian_toTotalWith V K E _)

end Single

variable {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)
  (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂) {B₁ B₂ : Prestack k}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {V₁ : 𝒱ᵒᵖ ⥤ sheafColours B₁} [V₁.Braided] {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂}
  [V₂.Braided] {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal] {𝒢 : ℕ → 𝒱 → Prop} {U : 𝒱}
  {m : ℕ} {hU : 𝒢 m U}

/-- A colour with one label is joined with one with further labels. -/
abbrev joinFurther (n : ℕ) : (pairObject.{u + 1} 0 n).points ⟶ (heckeObject (n + 1)).points :=
  pairJoin (NewLabels.Hom.label (furtherLabels.{u} n)) (NewLabels.Hom.surjective (furtherLabels n))

include hE hR₁ hR₂ hP hP₁ hP₂ in
/-- **The comparison of a word with a further label** is the product of those of the word and of the
label. -/
theorem ComparedLabels.exists_cons (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU) {V : 𝒱}
    {a : LabelWord x 𝒱} {w d : ℕ} {h : 𝒢 w a.total.unop} {h' : 𝒢 (w + d) (V ⊗ a.total.unop)}
    {x' : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op V))
      ((pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))} (hx : κ.Multiplies x' h h')
    {y : ColourComparison R₁ R₂ ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
      ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱))))}
    (hy : y.Commutes (κ.label h) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩))) (D) :
    ∃ (T₁ : 𝒳₁) (T₂ : 𝒳₂) (p : ColourComparison R₁ R₂ T₁ T₂) (δ : ColourComparison R₁ R₂
      ((colours K₁ V₁).obj (op (cons V a D : Paths (LabelWord x 𝒱))))
        ((coloursWith V₂ K₂ (J.obj ⟨w + d⟩)).obj (op (cons V a D : Paths (LabelWord x 𝒱))))),
      (∃ a₁ a₂, P₁.IsStronglyCocartesian (keepFirst 0 a.length) a₁ ∧
        P₂.IsStronglyCocartesian (keepFirst 0 a.length) a₂ ∧ p.Commutes x' a₁ a₂) ∧
      (∃ b₁ b₂, P₁.IsStronglyCocartesian (actFirstMap 0 a.length).points b₁ ∧
        P₂.IsStronglyCocartesian (actFirstMap 0 a.length).points b₂ ∧ p.Commutes y b₁ b₂) ∧
      (∃ j₁ j₂, P₁.IsStronglyCocartesian (joinFurther a.length) j₁ ∧
        P₂.IsStronglyCocartesian (joinFurther a.length) j₂ ∧ p.Commutes δ j₁ j₂) ∧
      δ.Commutes (κ.label (p := (cons V a D).total.unop) h') ((cons V a D).toTotal V₁ K₁)
        ((cons V a D).toTotalWith V₂ K₂ (J.obj ⟨w + d⟩)) := by
  have hs (i : Fin 2) : (joinFurther.{u} a.length).index i = some (0 : Fin 1) :=
    match i with
    | 0 => rfl
    | 1 => rfl
  have ht (i : Fin 1) : (NewLabels.colour.map (cons V a D).allLabels).index i = some (0 : Fin 1) :=
    match i with
    | 0 => rfl
  -- the pairs of colours, with their comparisons
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP₁.exists_parts (⟨0, Fin.elim0⟩, ⟨a.length, Fin.elim0⟩)
    (A := (pointColours V₁ K₁).obj (op V)) (B := (colours K₁ V₁).obj (op a)) (K₁.obj_colour _)
    (K₁.obj_colour _)
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP₂.exists_parts (⟨0, Fin.elim0⟩, ⟨a.length, Fin.elim0⟩)
    (A := (pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))
    (B := (coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op a)) (K₂.obj_colour _) (K₂.obj_colour _)
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := ColourComparison.existsUnique_pair ha₁ hb₁ ha₂ hb₂ x' y hE hR₁ hR₂
  obtain ⟨j₁, hj₁, e₁⟩ := exists_toCons V₁ K₁ V a D ha₁ hb₁
  obtain ⟨j₂, hj₂, e₂⟩ := exists_toConsWith V₂ K₂ V a D (Functor.Monoidal.μIso J ⟨w⟩ ⟨d⟩) ha₂ hb₂
  obtain ⟨δ, hδ, -⟩ := ColourComparison.existsUnique_product hE hR₁ hR₂ hP hs p hj₁ hj₂.toIsHomLift
  refine ⟨T₁, T₂, p, δ, ⟨a₁, a₂, ha₁, ha₂, fun {_ _} => hp⟩, ⟨b₁, b₂, hb₁, hb₂, fun {_ _} => hp'⟩,
    ⟨j₁, j₂, hj₁, hj₂, fun {_ _} => hδ⟩, ?_⟩
  -- where all labels of the word are equal
  obtain ⟨T₁', a₁', b₁', ha₁', hb₁'⟩ := hP₁.exists_parts (⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩)
    (A := (pointColours V₁ K₁).obj (op V)) (B := (pointColours V₁ K₁).obj a.total)
    (K₁.obj_colour _) (K₁.obj_colour _)
  obtain ⟨T₂', a₂', b₂', ha₂', hb₂'⟩ := hP₂.exists_parts (⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩)
    (A := (pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))
    (B := (pointColoursWith V₂ K₂ (J.obj ⟨w⟩)).obj a.total) (K₂.obj_colour _) (K₂.obj_colour _)
  obtain ⟨p', ⟨hq, hq'⟩, -⟩ := ColourComparison.existsUnique_pair ha₁' hb₁' ha₂' hb₂' x'
    (κ.label h) hE hR₁ hR₂
  have c₁ := a.isStronglyCocartesian_toTotal V₁ K₁
  have c₂ := a.isStronglyCocartesian_toTotalWith V₂ K₂ (J.obj ⟨w⟩)
  obtain ⟨l₁, hl₁, f₁, f₁'⟩ := hP₁.exists_hom_pair ha₁ hb₁ ha₁' hb₁' c₁.toIsHomLift
  obtain ⟨l₂, hl₂, f₂, f₂'⟩ := hP₂.exists_hom_pair ha₂ hb₂ ha₂' hb₂' c₂.toIsHomLift
  have hl : p.Commutes p' l₁ l₂ := by
    refine ColourComparison.commutes_pair ha₁' hb₁' ha₂' hb₂' hE hR₂ hq hq' ?_ ?_
    · rw [f₁, f₂]
      exact fun {_ _} => hp
    · rw [f₁', f₂']
      exact fun {_ _} => hp'.comp hy hb₁.toIsHomLift hb₂.toIsHomLift c₁.toIsHomLift
        c₂.toIsHomLift fun i => match i with
          | (0 : Fin 1) => rfl
  have hi (i : Fin 2) : (((joinMarked 0).app (allMarked.{u + 1} 0)).index i).isSome :=
    (congrArg Option.isSome (index_joinMarked (allMarked 0) i)).trans rfl
  have hn : p.Commutes (κ.label h') (j₁ ≫ (cons V a D).toTotal V₁ K₁)
      (j₂ ≫ (cons V a D).toTotalWith V₂ K₂ (J.obj ⟨w + d⟩)) :=
    (congrArg₂ (p.Commutes (κ.label h')) (e₁ ha₁' hb₁' f₁ f₁') (e₂ ha₂' hb₂' f₂ f₂')).mpr
      fun {_ _} => hl.comp (hx ha₁' hb₁' ha₂' hb₂' hq hq') hl₁ hl₂
        (K₁.isStronglyCocartesian_join (Q := allMarked 0) _ ha₁' hb₁').toIsHomLift
          (K₂.isStronglyCocartesian_join (Q := allMarked 0) _ ha₂' hb₂').toIsHomLift hi
  exact fun {_ _} => ColourComparison.Commutes.of_comp_left hE hR₁ hR₂ hP hδ hn hs hj₁
    hj₂.toIsHomLift ht ((cons V a D).isStronglyCocartesian_toTotal V₁ K₁)
      ((cons V a D).isStronglyCocartesian_toTotalWith V₂ K₂ (J.obj ⟨w + d⟩)).toIsHomLift

include hE hR₁ hR₂ hP hP₁ hP₂ in
/-- **Comparisons of words with irreducible labels.** -/
theorem ComparedLabels.exists_word (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU)
    -- the irreducible labels of degree `d`
    {I : ℕ → 𝒱 → Prop}
    -- a class of labels with their degrees
    {P : ℕ → 𝒱 → Prop} (h₁ : 𝒢 0 (𝟙_ 𝒱)) (h₁' : P 0 (𝟙_ 𝒱))
    -- a class of comparisons, for each degree
    {𝒥 : ℕ → ∀ {T₁ : 𝒳₁} {T₂ : 𝒳₂}, ColourComparison R₁ R₂ T₁ T₂ → Prop}
    (hκ : ∀ {w p} (h : 𝒢 w p), 𝒥 w (κ.label h))
    (hI : ∀ {d w V p} (_ : I d V) (h : 𝒢 w p) (_ : P w p), P (w + d) (V ⊗ p) ∧
      ∃ (h' : 𝒢 (w + d) (V ⊗ p)) (x : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op V))
        ((pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))), 𝒥 d x ∧ κ.Multiplies x h h')
    -- isomorphic colours
    (h𝒥 : ∀ {w T₁ T₂ L₁ L₂} {c : ColourComparison R₁ R₂ T₁ T₂} {d : ColourComparison R₁ R₂ L₁ L₂}
      {f₁ : T₁ ⟶ L₁} {f₂ : T₂ ⟶ L₂} {C : FactorisationOperad.{u + 1}} (_ : P₁.IsHomLift (𝟙 C) f₁)
      (_ : P₂.IsHomLift (𝟙 C) f₂) (_ : IsIso f₁) (_ : IsIso f₂) (_ : c.Commutes d f₁ f₂)
        (_ : 𝒥 w d), 𝒥 w c)
    -- a label beside a word
    (hJ : ∀ {V : 𝒱} {d : ℕ} (_ : I d V) {a : LabelWord x 𝒱} {e : Fin (a.length + 1) → ℕ}
      (_ : I (e 0) a.labels.1) (_ : ∀ j, I (e j.succ) (a.labels.2 j)) {w : ℕ} (_ : ∑ j, e j = w)
      {t : ℕ} {c : Fin (0 + a.length + 1 + 1) → Fin (t + 1)} {hc : Function.Surjective c}
      {T₁ L₁ T₂ L₂} {p : ColourComparison R₁ R₂ T₁ T₂} {x' : ColourComparison R₁ R₂
        ((pointColours V₁ K₁).obj (op V)) ((pointColoursWith V₂ K₂ (J.obj ⟨d⟩)).obj (op V))}
      {y : ColourComparison R₁ R₂ ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
        ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱))))}
      {δ : ColourComparison R₁ R₂ L₁ L₂} {a₁ a₂ b₁ b₂} {j₁ : T₁ ⟶ L₁} {j₂ : T₂ ⟶ L₂}
      (_ : p.Commutes x' a₁ a₂) (_ : p.Commutes y b₁ b₂) (_ : p.Commutes δ j₁ j₂)
      (_ : P₁.IsStronglyCocartesian (keepFirst 0 a.length) a₁)
      (_ : P₂.IsStronglyCocartesian (keepFirst 0 a.length) a₂)
      (_ : P₁.IsStronglyCocartesian (actFirstMap 0 a.length).points b₁)
      (_ : P₂.IsStronglyCocartesian (actFirstMap 0 a.length).points b₂)
      (_ : P₁.IsStronglyCocartesian (pairJoin c hc) j₁)
      (_ : P₂.IsStronglyCocartesian (pairJoin c hc) j₂) (_ : 𝒥 d x') (_ : 𝒥 w y), 𝒥 (w + d) δ)
    (a : LabelWord x 𝒱) {d : Fin (a.length + 1) → ℕ} (h₀ : I (d 0) a.labels.1)
    (hd : ∀ j, I (d j.succ) (a.labels.2 j)) {w : ℕ} (hw : ∑ j, d j = w) (h : 𝒢 w a.total.unop) :
    ∃ c : ColourComparison R₁ R₂ ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
        ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱)))),
      𝒥 w c ∧ c.Commutes (κ.label h) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)) := by
  suffices H : ∀ (a : LabelWord x 𝒱) {d : Fin (a.length + 1) → ℕ} (_ : I (d 0) a.labels.1)
      (_ : ∀ j, I (d j.succ) (a.labels.2 j)) {w : ℕ} (_ : ∑ j, d j = w),
      P w a.total.unop ∧ ∃ (h : 𝒢 w a.total.unop) (c : ColourComparison R₁ R₂
        ((colours K₁ V₁).obj (op (a : Paths (LabelWord x 𝒱))))
          ((coloursWith V₂ K₂ (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x 𝒱))))),
        𝒥 w c ∧ c.Commutes (κ.label h) (a.toTotal V₁ K₁) (a.toTotalWith V₂ K₂ (J.obj ⟨w⟩)) by
    obtain ⟨_, _, c, hc, hc'⟩ := H a h₀ hd hw
    exact ⟨c, hc, fun {_ _} => hc'⟩
  clear hd hw h h₀
  intro a
  induction a using consInduction with
  | nil U W D =>
    intro d h₀ _ w hw
    obtain rfl : 0 + d 0 = w := by
      rw [← hw, Nat.zero_add]
      exact (Fin.sum_univ_succ d).trans (by simp) |>.symm
    obtain ⟨hp, h, -⟩ := hI h₀ h₁ h₁'
    have e₁ := isStronglyCocartesian_toTotal_single (x := x) V₁ K₁ (U := U) (W := W) (D := D)
    have e₂ := isStronglyCocartesian_toTotalWith_single (x := x) V₂ K₂ (U := U) (W := W) (D := D)
      (J.obj ⟨0 + d 0⟩)
    have i₁ := Functor.IsStronglyCocartesian.isIso_of_base_isIso P₁
      (𝟙 (heckeObject.{u + 1} 0).points) (toTotal (x := x) V₁ K₁ ⟨0, (U, W), D⟩)
    have i₂ := Functor.IsStronglyCocartesian.isIso_of_base_isIso P₂
      (𝟙 (heckeObject.{u + 1} 0).points) (toTotalWith (x := x) V₂ K₂ (J.obj ⟨0 + d 0⟩)
        ⟨0, (U, W), D⟩)
    obtain ⟨c, hc⟩ := ColourComparison.exists_commutes_isIso hE hR₁ hR₂ hP (κ.label h) i₁ i₂
      e₁.toIsHomLift e₂.toIsHomLift
    exact ⟨hp, h, c, h𝒥 e₁.toIsHomLift e₂.toIsHomLift i₁ i₂ hc (hκ h), fun {_ _} => hc⟩
  | cons U a D ih =>
    intro d h₀ hd w hw
    obtain rfl : ∑ j : Fin (a.length + 1), d j.succ + d 0 = w := by
      rw [← hw, Nat.add_comm]
      exact (Fin.sum_univ_succ d).symm
    obtain ⟨hp, h, c, hc, hc'⟩ := ih (d := fun j => d j.succ) (hd 0) (fun j => hd j.succ) rfl
    obtain ⟨hp', h', y, hy, hy'⟩ := hI h₀ h hp
    have hp'' : P (∑ j : Fin (a.length + 1), d j.succ + d 0) (cons U a D).total.unop := hp'
    have h'' : 𝒢 (∑ j : Fin (a.length + 1), d j.succ + d 0) (cons U a D).total.unop := h'
    obtain ⟨T₁, T₂, p, δ, ⟨a₁, a₂, ha₁, ha₂, e₁⟩, ⟨b₁, b₂, hb₁, hb₂, e₂⟩, ⟨j₁, j₂, hj₁, hj₂, e₃⟩,
      hδ⟩ := κ.exists_cons hE hR₁ hR₂ hP hP₁ hP₂ hy' hc' D
    refine ⟨hp'', h'', δ, ?_, hδ⟩
    exact hJ h₀ (a := a) (e := fun j => d j.succ) (hd 0) (fun j => hd j.succ) rfl (p := p) (x' := y)
      (y := c) (δ := δ) (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (j₁ := j₁) (j₂ := j₂) e₁ e₂ e₃
        ha₁ ha₂ hb₁ hb₂ hj₁ hj₂ hy hc

end MainEquivalence.LabelWord

end
