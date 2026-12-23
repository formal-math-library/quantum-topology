import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValueComparisons
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions

/-!
# Actions that begin with a map

A colour may act on a module after a map of both.  Then the new colour acts on the new module, and
comparisons of the values are those for the new colour and the new module.

## Main results

* `SatakeTheory.ColourBeside.exists_comp_eq`: the new colour acts on the new module.
* `SatakeTheory.MainEquivalence.ComparesValues.exists_comp_eq`: comparisons.
-/

universe u w

open CategoryTheory InfinityCat LanglandsStatement
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

section Pairs

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳} {X X' Y : PlainOperator.{w}} {a : X ⟶ X'}
  {l : PlainOperator.moduleObject X.size ⟶ PlainOperator.moduleObject X'.size} {K K' : 𝒳}
  {hK : P.obj K = X.points} {hK' : P.obj K' = X'.points} {M M' W N : 𝒴}

/-- **An action that begins with a map of the colour and of the module** is the action of the new
colour on the new module. -/
theorem ColourBeside.exists_comp_eq (hc : IsColouring P P' c)
    (w : ColourBeside P P' c ⟨X, K, hK⟩ M W) (hl : a ≫ X'.toModule = X.toModule ≫ l) {γ : K ⟶ K'}
    (hγ : P.IsStronglyCocartesian (PlainOperator.colours.map a) γ) {m : M ⟶ M'}
    (hm : P'.IsStronglyCocartesian l m) {g : X' ⟶ Y} {φ : W ⟶ N}
    (hφ : P'.IsStronglyCocartesian (a ≫ g) φ) :
    ∃ (W' : 𝒴) (w' : ColourBeside P P' c ⟨X', K', hK'⟩ M' W') (r : W ⟶ W') (f : W' ⟶ N),
      P'.IsStronglyCocartesian a r ∧ P'.IsStronglyCocartesian g f ∧ r ≫ f = φ ∧
        c.map r ≫ w'.colour.hom = w.colour.hom ≫ γ ∧ r ≫ w'.toModule = w.toModule ≫ m := by
  obtain ⟨W', m', γ', hm', hγ'⟩ := hc.exists_pair X' (IsHomLift.codomain_eq P' l m) hK'
  have h₁ : P'.IsStronglyCocartesian X.toModule w.toModule := w.isStronglyCocartesian_toModule
  have h₂ : P'.IsStronglyCocartesian (a ≫ X'.toModule) (w.toModule ≫ m) := by
    rw [hl]
    infer_instance
  have h₃ : P.IsHomLift (𝟙 X.points) w.colour.hom := w.isHomLift_colour
  have h₄ : P.IsStronglyCocartesian (PlainOperator.colours.map a)
      (w.colour.hom ≫ γ ≫ γ'.symm.hom) := by
    have h : P.IsStronglyCocartesian (𝟙 (PlainOperator.colours.obj X) ≫
      PlainOperator.colours.map a ≫ 𝟙 (PlainOperator.colours.obj X'))
        (w.colour.hom ≫ γ ≫ γ'.symm.hom) := by
      have : P.IsHomLift (𝟙 (PlainOperator.colours.obj X')) γ'.symm.hom :=
        @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ γ' hγ'
      have : P.IsHomLift (𝟙 (PlainOperator.colours.obj X)) w.colour.hom := h₃
      infer_instance
    rwa [Category.id_comp, Category.comp_id] at h
  obtain ⟨r, hr, hrc, hrm⟩ := hc.exists_isStronglyCocartesian hm' h₄ h₂
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (p := P') (f := a)
    (φ := r) g (a ≫ g) rfl φ
  refine ⟨W', ⟨γ', m', hγ', hm'⟩, r, f, hr, ?_, hf', ?_, hrm⟩
  · have : P'.IsStronglyCocartesian (a ≫ g) (r ≫ f) := hf'.symm ▸ hφ
    exact Functor.IsStronglyCocartesian.of_comp P' (f := a) (φ := r)
  · rw [hrc]
    simp

end Pairs

open MainEquivalence

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ : Type*} [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂] [Category* 𝒴₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {t : PlainOperator.{u + 1} ⥤ O} {R₁ : ImagedReadings hlift hfac (P₁' ⋙ t)}
  {R₂ : ImagedReadings hlift hfac (P₂' ⋙ t)} {Z : ObjectProperty (Operation π)}
  {z₁ : ColoursAlone P₁ P₁' c₁} {z₂ : ColoursAlone P₂ P₂' c₂}
  {𝒯 : ObjectProperty PlainOperator.{u + 1}} {X X' Y : PlainOperator.{u + 1}} {a : X ⟶ X'}
  {l : PlainOperator.moduleObject X.size ⟶ PlainOperator.moduleObject X'.size}
  {K₁ K₁' : 𝒳₁} {K₂ K₂' : 𝒳₂} {h₁ : P₁.obj K₁ = X.points} {h₁' : P₁.obj K₁' = X'.points}
  {h₂ : P₂.obj K₂ = X.points} {h₂' : P₂.obj K₂' = X'.points} {M₁ M₁' W₁ N₁ : 𝒴₁}
  {M₂ M₂' W₂ N₂ : 𝒴₂}

/-- **Comparisons of values are those after a map of the colours and of the modules**, if the
actions begin with it. -/
theorem MainEquivalence.ComparesValues.exists_comp_eq (H : ComparesValues R₁ R₂ Z z₁ z₂ 𝒯)
    (hc₁ : IsColouring P₁ P₁' c₁) (hc₂ : IsColouring P₂ P₂' c₂) (hY : 𝒯 Y)
    (w₁ : ColourBeside P₁ P₁' c₁ ⟨X, K₁, h₁⟩ M₁ W₁) (w₂ : ColourBeside P₂ P₂' c₂ ⟨X, K₂, h₂⟩ M₂ W₂)
    (hl : a ≫ X'.toModule = X.toModule ≫ l) {γ₁ : K₁ ⟶ K₁'}
    (hγ₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map a) γ₁) {γ₂ : K₂ ⟶ K₂'}
    (hγ₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map a) γ₂) {m₁ : M₁ ⟶ M₁'}
    (hm₁ : P₁'.IsStronglyCocartesian l m₁) {m₂ : M₂ ⟶ M₂'} (hm₂ : P₂'.IsStronglyCocartesian l m₂)
    {g : X' ⟶ Y} {φ₁ : W₁ ⟶ N₁} (hφ₁ : P₁'.IsStronglyCocartesian (a ≫ g) φ₁) {φ₂ : W₂ ⟶ N₂}
    (hφ₂ : P₂'.IsStronglyCocartesian (a ≫ g) φ₂)
    {κ : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X, K₁, h₁⟩) (z₂.alone.obj ⟨X, K₂, h₂⟩)}
    {κ' : Comparison R₁ R₂ Z (z₁.alone.obj ⟨X', K₁', h₁'⟩) (z₂.alone.obj ⟨X', K₂', h₂'⟩)}
    (hκ : κ.Commutes κ' (z₁.alone.map ⟨a, γ₁, hγ₁.toIsHomLift⟩)
      (z₂.alone.map ⟨a, γ₂, hγ₂.toIsHomLift⟩)) {d : Comparison R₁ R₂ Z M₁ M₂}
    {d' : Comparison R₁ R₂ Z M₁' M₂'} (hd : d.Commutes d' m₁ m₂) {b : Comparison R₁ R₂ Z W₁ W₂}
    (hb : b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂))
    (hb' : b.Commutes d w₁.toModule w₂.toModule) {δ : Comparison R₁ R₂ Z N₁ N₂}
    (hδ : b.Commutes δ φ₁ φ₂) :
    ∃ (W₁' : 𝒴₁) (w₁' : ColourBeside P₁ P₁' c₁ ⟨X', K₁', h₁'⟩ M₁' W₁') (f₁ : W₁' ⟶ N₁) (W₂' : 𝒴₂)
      (w₂' : ColourBeside P₂ P₂' c₂ ⟨X', K₂', h₂'⟩ M₂' W₂') (f₂ : W₂' ⟶ N₂)
      (b' : Comparison R₁ R₂ Z W₁' W₂'), P₁'.IsStronglyCocartesian g f₁ ∧
        P₂'.IsStronglyCocartesian g f₂ ∧ b'.Commutes κ' (w₁'.toColour z₁) (w₂'.toColour z₂) ∧
          b'.Commutes d' w₁'.toModule w₂'.toModule ∧ b'.Commutes δ f₁ f₂ := by
  obtain ⟨W₁', w₁', r₁, f₁, hr₁, hf₁, rfl, e₁, e₁'⟩ :=
    w₁.exists_comp_eq (hK' := h₁') hc₁ hl hγ₁ hm₁ hφ₁
  obtain ⟨W₂', w₂', r₂, f₂, hr₂, hf₂, rfl, e₂, e₂'⟩ :=
    w₂.exists_comp_eq (hK' := h₂') hc₂ hl hγ₂ hm₂ hφ₂
  obtain ⟨b', ⟨h, h'⟩, -⟩ := H.existsUnique_pair rfl w₁' w₂' κ' d'
  have hr : b.Commutes b' r₁ r₂ := by
    refine H.commutes rfl w₁' w₂' h h' ?_ ?_
    · rw [w₁.comp_toColour w₁' z₁ ⟨a, γ₁, hγ₁.toIsHomLift⟩ hr₁.toIsHomLift e₁,
        w₂.comp_toColour w₂' z₂ ⟨a, γ₂, hγ₂.toIsHomLift⟩ hr₂.toIsHomLift e₂]
      exact hb.comp hκ
    · rw [e₁', e₂']
      exact hb'.comp hd
  exact ⟨W₁', w₁', f₁, W₂', w₂', f₂, b', hf₁, hf₂, h, h', H.commutes_of_comp hc₁ hY hr₁
    hf₁.toIsHomLift hr₂.toIsHomLift hf₂.toIsHomLift hr hδ⟩

end SatakeTheory

end
