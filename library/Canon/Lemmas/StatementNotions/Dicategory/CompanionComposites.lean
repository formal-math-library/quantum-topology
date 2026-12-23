/-
Composites of the 1-morphisms that isomorphisms of 0-cells of a dicategory object give.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.StatementNotions.Dicategory.CompanionSquares

/-!
# Composites of companions

The 1-morphism that a composite of isomorphisms of 0-cells gives is isomorphic to the composite of
their 1-morphisms, and the squares of isomorphisms of 1-cells compose along it.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.companionComp`: the comparison for composites.

## Main results

* `StatementNotions.HomotopyTwoCategory.companionSquare_paste`: squares with a common side compose.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {a b c a' b' c' a'' b'' : HomotopyTwoCategory C}

/-- Isomorphisms of 1-cells compose over those of 0-cells. -/
theorem IsOver.comp {D : a ⟶ b} {E : a' ⟶ b'} {F : a'' ⟶ b''} {φ : a.cell ⟶ a'.cell}
    {ψ : b.cell ⟶ b'.cell} {i : D.as.1 ⟶ E.as.1} (h : IsOver φ ψ i) {φ' : a'.cell ⟶ a''.cell}
    {ψ' : b'.cell ⟶ b''.cell} {j : E.as.1 ⟶ F.as.1} (h' : IsOver φ' ψ' j) :
    IsOver (φ ≫ φ') (ψ ≫ ψ') (i ≫ j) :=
  ⟨C.s₀.toFunctor.map_comp i j ▸ isEqUpTo_comp h.1 h'.1,
    C.t₀.toFunctor.map_comp i j ▸ isEqUpTo_comp h.2 h'.2⟩

/-- The isomorphism from an identity to the 1-morphism of `ψ`, along an isomorphism `φ` before. -/
theorem isOver_shift (φ : a.cell ⟶ a'.cell) (ψ : a'.cell ⟶ a''.cell) :
    IsOver (D := 𝟙 a) (E := companionHom ψ) φ (φ ≫ ψ)
      (C.id₁.toFunctor.map φ ≫ companionArrow ψ) := by
  have := (isOver_idMap φ).comp (isOver_companionArrow ψ)
  rwa [Category.comp_id] at this

/-- The 1-morphism of a composite is the composite of the 1-morphisms. -/
def companionComp (φ : a.cell ⟶ a'.cell) (ψ : a'.cell ⟶ a''.cell) :
    companionHom (φ ≫ ψ) ≅ companionHom φ ≫ companionHom ψ :=
  transport (D := 𝟙 a) (E := 𝟙 a ≫ 𝟙 a) (E' := companionHom φ ≫ companionHom ψ)
    (isOver_companionArrow (φ ≫ ψ)) ((isOver_companionArrow φ).mapH (isOver_shift φ ψ))
    (λ_ (𝟙 a)).symm

/-- Composites of isomorphisms, one after the other and side by side. -/
theorem mapH_comp_mapH {X X' X'' Y Y' Y'' : C.C₁.carrier} {p : X ⟶ X'} {p' : X' ⟶ X''}
    {p'' : X ⟶ X''} {q : Y ⟶ Y'} {q' : Y' ⟶ Y''} {q'' : Y ⟶ Y''} (hp : p ≫ p' = p'')
    (hq : q ≫ q' = q'') (w w' w'') : mapH p q w ≫ mapH p' q' w' = mapH p'' q'' w'' := by
  subst hp hq
  exact (C.hcomp.toFunctor.map_comp _ _).symm

/-- The comparison of composites corresponds to the composite of identities. -/
theorem corresponds_companionComp (φ : a.cell ⟶ a'.cell) (ψ : a'.cell ⟶ a''.cell) :
    Corresponds (D := 𝟙 a) (E := 𝟙 a ≫ 𝟙 a) (E' := companionHom φ ≫ companionHom ψ)
      (companionArrow (φ ≫ ψ)) (mapH (companionArrow φ) (C.id₁.toFunctor.map φ ≫ companionArrow ψ)
        ((isOver_companionArrow φ).composable (isOver_shift φ ψ))) (λ_ (𝟙 a)).inv
      (companionComp φ ψ).hom :=
  corresponds_transport (D := 𝟙 a) (E := 𝟙 a ≫ 𝟙 a) (E' := companionHom φ ≫ companionHom ψ) _ _
    (λ_ (𝟙 a)).symm

/-- Squares with a common side compose. -/
theorem companionSquare_paste {D : a ⟶ b} {E : a' ⟶ b'} {F : a'' ⟶ b''} {φ : a.cell ⟶ a'.cell}
    {ψ : b.cell ⟶ b'.cell} {φ' : a'.cell ⟶ a''.cell} {ψ' : b'.cell ⟶ b''.cell}
    {i : D.as.1 ⟶ E.as.1} {j : E.as.1 ⟶ F.as.1} (h : IsOver φ ψ i) (h' : IsOver φ' ψ' j) :
    D ◁ (companionComp ψ ψ').hom ≫ (pasteNat (companionSquare h) (companionSquare h')).hom =
      (companionSquare (h.comp h')).hom ≫ (companionComp φ φ').hom ▷ F := by
  have hD := isOver_id D
  have cφ := isOver_companionArrow φ
  have cψ := isOver_companionArrow ψ
  have sφ := isOver_shift φ φ'
  have sψ := isOver_shift ψ ψ'
  have t : Corresponds (D := D ≫ 𝟙 b) (E := 𝟙 a ≫ D) (D' := E ≫ companionHom ψ')
      (E' := companionHom φ' ≫ F) (mapH i (C.id₁.toFunctor.map ψ ≫ companionArrow ψ')
        (h.composable sψ)) (mapH (C.id₁.toFunctor.map φ ≫ companionArrow φ') (i ≫ j)
          (sφ.composable (h.comp h'))) ((ρ_ D).hom ≫ (λ_ D).inv) (companionSquare h').hom := by
    have l := corresponds_leftUnitor i h.1 ((isOver_idMap φ).composable h)
    refine (((corresponds_rightUnitor i h.2 (h.composable (isOver_idMap ψ))).comp
      (l.symm l.source l.target)).trans (isSquare_companionSquare h')).congr
        (mapH_comp_mapH (Category.comp_id i) rfl _ _ _) (mapH_comp_mapH rfl rfl _ _ _) rfl
  have k₁ := (corresponds_companionComp ψ ψ').whiskerLeft (hD.composable
    (isOver_companionArrow (ψ ≫ ψ'))) (hD.composable (cψ.mapH sψ))
  have k₂ := corresponds_associator (𝟙 D.as.1) (companionArrow ψ) _ (hD.composable cψ)
    (cψ.composable sψ) ((hD.mapH cψ).composable sψ) (hD.composable (cψ.mapH sψ))
  have k₃ := (isSquare_companionSquare h).whiskerRight ((hD.mapH cψ).composable sψ)
    ((cφ.mapH h).composable sψ)
  have k₄ := corresponds_associator (companionArrow φ) i _ (cφ.composable h) (h.composable sψ)
    ((cφ.mapH h).composable sψ) (cφ.composable (h.mapH sψ))
  have k₅ := t.whiskerLeft (cφ.composable (h.mapH sψ)) (cφ.composable (sφ.mapH (h.comp h')))
  have k₆ := corresponds_associator (companionArrow φ) _ (i ≫ j) (cφ.composable sφ)
    (sφ.composable (h.comp h')) ((cφ.mapH sφ).composable (h.comp h'))
      (cφ.composable (sφ.mapH (h.comp h')))
  have k₇ := (corresponds_companionComp φ φ').whiskerRight
    ((isOver_companionArrow (φ ≫ φ')).composable (h.comp h')) ((cφ.mapH sφ).composable (h.comp h'))
  have l := k₁.comp ((k₂.symm k₂.source k₂.target).comp (k₃.comp (k₄.comp (k₅.comp
    (k₆.symm k₆.source k₆.target)))))
  refine Eq.trans ?_ ((l.congr rfl rfl ?_).unique
    ((isSquare_companionSquare (h.comp h')).comp k₇))
  · simp [pasteNat]
  · simp only [whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- A pseudofunctor takes the exchange of identities to that of identities. -/
theorem map₂_exchange {A B : Type*} [Bicategory A] [Bicategory B] (T : A ⥤ᵖ B) {x y : A}
    (f : x ⟶ y) : T.map f ◁ (T.mapId y).inv ≫ (T.mapComp f (𝟙 y)).inv ≫
      T.map₂ ((ρ_ f).hom ≫ (λ_ f).inv) ≫ (T.mapComp (𝟙 x) f).hom =
        ((ρ_ (T.map f)).hom ≫ (λ_ (T.map f)).inv) ≫ (T.mapId x).inv ▷ T.map f := by
  have h : T.map₂ (λ_ f).inv ≫ (T.mapComp (𝟙 x) f).hom =
      (λ_ (T.map f)).inv ≫ (T.mapId x).inv ▷ T.map f := by
    rw [← cancel_epi (T.map₂ (λ_ f).hom), ← Category.assoc, ← T.map₂_comp, Iso.hom_inv_id,
      T.map₂_id, T.map₂_left_unitor]
    simp
  rw [T.map₂_comp, Category.assoc, h, T.map₂_right_unitor]
  simp

/-- A pseudofunctor takes two squares with isomorphic sides to such squares. -/
theorem map₂_square {A B : Type*} [Bicategory A] [Bicategory B] (T : A ⥤ᵖ B) {x y x' y' : A}
    {f : x ⟶ x'} {f' : y ⟶ y'} {g k : x ⟶ y} {g' k' : x' ⟶ y'} {s : f ≫ k' ⟶ k ≫ f'}
    {t : f ≫ g' ⟶ g ≫ f'} {v : g' ⟶ k'} {w : g ⟶ k} (h : f ◁ v ≫ s = t ≫ w ▷ f') :
    T.map f ◁ T.map₂ v ≫ (T.mapComp f k').inv ≫ T.map₂ s ≫ (T.mapComp k f').hom =
      ((T.mapComp f g').inv ≫ T.map₂ t ≫ (T.mapComp g f').hom) ≫ T.map₂ w ▷ T.map f' := by
  have l := congrArg (T.map₂ · ≫ (T.mapComp k f').hom) h
  simp only [T.map₂_comp, T.map₂_whisker_left, T.map₂_whisker_right, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] at l
  rw [← cancel_epi (T.mapComp f g').hom]
  simpa using l

end StatementNotions.HomotopyTwoCategory
