/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.BaseChange
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# Exchange maps composed from mates

A base-change map is composed from adjunctions and comparison isomorphisms. How this is done does
not depend on what the direct and inverse image functors are: it is described here for arbitrary
functors, together with the two formal facts about it.

## Main definitions

* `SatakeTheory.BaseChange.IsMateComposite`: a transformation composed from the mates of two squares.
* `SatakeTheory.BaseChange.IsExchangeMap`: the same over the squares of a base-change map.

## Main results

* `SatakeTheory.BaseChange.IsExchangeMap.isIso`
* `SatakeTheory.BaseChange.exists_isExchangeMap`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands ProperComparison

noncomputable section

namespace SatakeTheory.BaseChange

section Formal

variable {A B C D A' B' E : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* A'] [Category* B'] [Category* E] {F : A ⥤ B} {F₁ : A' ⥤ C} {F' : B' ⥤ D} {K : D ⥤ C}
  {K' : B' ⥤ A'} {G : B ⥤ D} {G' : A ⥤ B'} {p : B ⥤ C} {p₁ : A ⥤ A'} {r : C ⥤ D} {r' : A' ⥤ B'}
  {s : B ⥤ A} {s₁ : C ⥤ A'}

variable (F F₁ F' K K' G G' p p₁ r r' s s₁) in
/-- A transformation that is composed, after the functor `i`, from the mate of a square and the
inverse of the mate of another one. -/
def IsMateComposite (i : D ⥤ E) (e : (F ⋙ G) ⋙ i ⟶ (G' ⋙ F') ⋙ i) : Prop :=
  ∃ (adjf : s ⊣ F) (adjf₁ : s₁ ⊣ F₁) (adjγ : K ⊣ r) (adjγ' : K' ⊣ r') (a : p ⋙ r ≅ G)
    (a' : p₁ ⋙ r' ≅ G') (b : p ⋙ s₁ ≅ s ⋙ p₁) (c : F' ⋙ K ≅ K' ⋙ F₁)
    (_ : IsIso (mateEquiv adjγ' adjγ (TwoSquare.mk _ _ _ _ c.hom)).natTrans),
    e = Functor.whiskerRight (Functor.whiskerLeft F a.inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (mateEquiv adjf adjf₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans r ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft p₁ (inv (mateEquiv adjγ' adjγ (TwoSquare.mk _ _ _ _ c.hom)).natTrans) ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight a'.hom F') i

/-- It is invertible if the first mate is. -/
theorem IsMateComposite.isIso {i : D ⥤ E} {e : (F ⋙ G) ⋙ i ⟶ (G' ⋙ F') ⋙ i}
    (h : IsMateComposite F F₁ F' K K' G G' p p₁ r r' s s₁ i e)
    (hm : ∀ (adjf : s ⊣ F) (adjf₁ : s₁ ⊣ F₁) (b : p ⋙ s₁ ≅ s ⋙ p₁),
      IsIso (mateEquiv adjf adjf₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans) : IsIso e := by
  obtain ⟨adjf, adjf₁, _, _, _, _, b, _, _, rfl⟩ := h
  have := hm adjf adjf₁ b
  infer_instance

/-- Adjunctions and comparison isomorphisms give such a transformation. -/
theorem exists_isMateComposite (i : D ⥤ E) (adjf : Nonempty (s ⊣ F)) (adjf₁ : Nonempty (s₁ ⊣ F₁))
    (a : Nonempty (p ⋙ r ≅ G)) (a' : Nonempty (p₁ ⋙ r' ≅ G')) (b : Nonempty (p ⋙ s₁ ≅ s ⋙ p₁))
    (c : ∃ (adjγ : K ⊣ r) (adjγ' : K' ⊣ r') (c : F' ⋙ K ≅ K' ⋙ F₁),
      IsIso (mateEquiv adjγ' adjγ (TwoSquare.mk _ _ _ _ c.hom)).natTrans) :
    ∃ e, IsMateComposite F F₁ F' K K' G G' p p₁ r r' s s₁ i e :=
  let ⟨adjγ, adjγ', c, h⟩ := c
  ⟨_, adjf.some, adjf₁.some, adjγ, adjγ', a.some, a'.some, b.some, c, h, rfl⟩

end Formal

variable {k : Type u} [Field k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

section Exchange

variable
  (push : ∀ {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (_ : X ⟶ Y),
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))
  (pull : ∀ {X Y : Over (Spec (CommRingCat.of k))}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] (_ : X ⟶ Y)
    [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom],
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
  (star : ∀ {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] (_ : X ⟶ Y)
    [QuasiCompact X.hom],
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
  {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact Y.hom]
  [Smooth Y'.hom] [Smooth Y''.hom] [QuasiCompact Y''.hom] [Smooth Z.hom] [QuasiCompact Z.hom]

/-- The condition of `IsBaseChangeMap` on a natural transformation, for arbitrary functors in
place of the direct image and of the two inverse images. -/
def IsExchangeMap (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y')
    (e : (holonomicComplexes Y).ι ⋙ push f ⋙ pull g ⟶
      (holonomicComplexes Y).ι ⋙ pull g' ⋙ push f') : Prop :=
  ∃ (P Q : Over (Spec (CommRingCat.of k))) (_ : Smooth P.hom) (_ : IsSeparated P.hom)
    (_ : QuasiCompact P.hom) (_ : Smooth Q.hom) (_ : IsSeparated Q.hom) (_ : QuasiCompact Q.hom)
    (q : P ⟶ Y'') (p : P ⟶ Y') (γ : Y'' ⟶ P) (p₁ : Q ⟶ Y) (f₁ : Q ⟶ P) (γ' : Z ⟶ Q),
    IsPullback q.left p.left Y''.hom Y'.hom ∧ γ ≫ q = 𝟙 Y'' ∧ γ ≫ p = g ∧
    IsPullback p₁.left f₁.left f.left p.left ∧ IsPullback γ'.left f'.left f₁.left γ.left ∧
    γ' ≫ p₁ = g' ∧
    ∃ (hf : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((push f).obj M))
      (hf₁ : ∀ M, holonomicComplexes Q M → holonomicComplexes P ((push f₁).obj M))
      (hf' : ∀ M, holonomicComplexes Z M → holonomicComplexes Y'' ((push f').obj M))
      (hc : ∀ M, holonomicComplexes Y'' M → holonomicComplexes P ((push γ).obj M))
      (hc' : ∀ M, holonomicComplexes Z M → holonomicComplexes Q ((push γ').obj M))
      (hg : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y'' ((pull g).obj M))
      (hg' : ∀ M, holonomicComplexes Y M → holonomicComplexes Z ((pull g').obj M))
      (hp : ∀ M, holonomicComplexes Y' M → holonomicComplexes P ((pull p).obj M))
      (hp₁ : ∀ M, holonomicComplexes Y M → holonomicComplexes Q ((pull p₁).obj M))
      (hr : ∀ M, holonomicComplexes P M → holonomicComplexes Y'' ((pull γ).obj M))
      (hr' : ∀ M, holonomicComplexes Q M → holonomicComplexes Z ((pull γ').obj M))
      (hs : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y ((star f).obj M))
      (hs₁ : ∀ M, holonomicComplexes P M → holonomicComplexes Q ((star f₁).obj M)),
      IsMateComposite (holonomicRestrict hf) (holonomicRestrict hf₁) (holonomicRestrict hf')
        (holonomicRestrict hc) (holonomicRestrict hc') (holonomicRestrict hg)
        (holonomicRestrict hg') (holonomicRestrict hp) (holonomicRestrict hp₁)
        (holonomicRestrict hr) (holonomicRestrict hr') (holonomicRestrict hs)
        (holonomicRestrict hs₁) (holonomicComplexes Y'').ι e

variable {push pull star} {g' : Z ⟶ Y} {f' : Z ⟶ Y''} {f : Y ⟶ Y'} {g : Y'' ⟶ Y'}

/-- An exchange map is invertible if all mates along projections are. -/
theorem IsExchangeMap.isIso [IsSeparated Y.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
    [IsSeparated Y''.hom]
    (hm : ∀ {W X Y Pr Q : SmoothVariety k} (f : X ⟶ Y) (q : Pr ⟶ W) (p : Pr ⟶ Y) (p₁ : Q ⟶ X)
      (f₁ : Q ⟶ Pr)
      (_ : IsPullback (toSchemeHom q) (toSchemeHom p) W.obj.hom Y.obj.hom)
      (_ : IsPullback (toSchemeHom p₁) (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom p))
      {hf : ∀ M, holonomicComplexes X.obj M → holonomicComplexes Y.obj ((push f.hom).obj M)}
      {hf₁ : ∀ M, holonomicComplexes Q.obj M → holonomicComplexes Pr.obj ((push f₁.hom).obj M)}
      {hp : ∀ M, holonomicComplexes Y.obj M → holonomicComplexes Pr.obj ((pull p.hom).obj M)}
      {hp₁ : ∀ M, holonomicComplexes X.obj M → holonomicComplexes Q.obj ((pull p₁.hom).obj M)}
      {hs : ∀ M, holonomicComplexes Y.obj M → holonomicComplexes X.obj ((star f.hom).obj M)}
      {hs₁ : ∀ M, holonomicComplexes Pr.obj M → holonomicComplexes Q.obj ((star f₁.hom).obj M)}
      (adjf : holonomicRestrict hs ⊣ holonomicRestrict hf)
      (adjf₁ : holonomicRestrict hs₁ ⊣ holonomicRestrict hf₁)
      (b : holonomicRestrict hp ⋙ holonomicRestrict hs₁ ≅
        holonomicRestrict hs ⋙ holonomicRestrict hp₁),
      IsIso (mateEquiv adjf adjf₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans)
    {e : (holonomicComplexes Y).ι ⋙ push f ⋙ pull g ⟶ (holonomicComplexes Y).ι ⋙ pull g' ⋙ push f'}
    (h : IsExchangeMap push pull star g' f' f g e) : IsIso e := by
  obtain ⟨P, Q, _, _, _, _, _, _, q, p, γ, p₁, f₁, γ', hP, -, -, hQ, -, -, h⟩ := h
  obtain ⟨hf, hf₁, hf', hc, hc', hg, hg', hp, hp₁, hr, hr', hs, hs₁, h⟩ := h
  exact h.isIso fun adjf adjf₁ b => hm (W := ⟨Y'', ‹_›, ‹_›, ‹_›⟩) (X := ⟨Y, ‹_›, ‹_›, ‹_›⟩)
    (Y := ⟨Y', ‹_›, ‹_›, ‹_›⟩) (Pr := ⟨P, ‹_›, ‹_›, ‹_›⟩) (Q := ⟨Q, ‹_›, ‹_›, ‹_›⟩)
    (ObjectProperty.homMk f) (ObjectProperty.homMk q) (ObjectProperty.homMk p)
    (ObjectProperty.homMk p₁) (ObjectProperty.homMk f₁) hP hQ adjf adjf₁ b

/-- An exchange map from a product, a graph and a composite of mates. -/
theorem exists_isExchangeMap {P Q : Over (Spec (CommRingCat.of k))} (hP : Smooth P.hom)
    (hP' : IsSeparated P.hom) (hP'' : QuasiCompact P.hom) (hQ : Smooth Q.hom)
    (hQ' : IsSeparated Q.hom) (hQ'' : QuasiCompact Q.hom) {q : P ⟶ Y''} {p : P ⟶ Y'} {γ : Y'' ⟶ P}
    {p₁ : Q ⟶ Y} {f₁ : Q ⟶ P} {γ' : Z ⟶ Q}
    (h₁ : IsPullback q.left p.left Y''.hom Y'.hom) (h₂ : γ ≫ q = 𝟙 Y'') (h₃ : γ ≫ p = g)
    (h₄ : IsPullback p₁.left f₁.left f.left p.left)
    (h₅ : IsPullback γ'.left f'.left f₁.left γ.left) (h₆ : γ' ≫ p₁ = g')
    {hf : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((push f).obj M)}
    {hf₁ : ∀ M, holonomicComplexes Q M → holonomicComplexes P ((push f₁).obj M)}
    {hf' : ∀ M, holonomicComplexes Z M → holonomicComplexes Y'' ((push f').obj M)}
    {hc : ∀ M, holonomicComplexes Y'' M → holonomicComplexes P ((push γ).obj M)}
    {hc' : ∀ M, holonomicComplexes Z M → holonomicComplexes Q ((push γ').obj M)}
    {hg : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y'' ((pull g).obj M)}
    {hg' : ∀ M, holonomicComplexes Y M → holonomicComplexes Z ((pull g').obj M)}
    {hp : ∀ M, holonomicComplexes Y' M → holonomicComplexes P ((pull p).obj M)}
    {hp₁ : ∀ M, holonomicComplexes Y M → holonomicComplexes Q ((pull p₁).obj M)}
    {hr : ∀ M, holonomicComplexes P M → holonomicComplexes Y'' ((pull γ).obj M)}
    {hr' : ∀ M, holonomicComplexes Q M → holonomicComplexes Z ((pull γ').obj M)}
    {hs : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y ((star f).obj M)}
    {hs₁ : ∀ M, holonomicComplexes P M → holonomicComplexes Q ((star f₁).obj M)}
    (h : ∃ e, IsMateComposite (holonomicRestrict hf) (holonomicRestrict hf₁) (holonomicRestrict hf')
      (holonomicRestrict hc) (holonomicRestrict hc') (holonomicRestrict hg) (holonomicRestrict hg')
      (holonomicRestrict hp) (holonomicRestrict hp₁) (holonomicRestrict hr) (holonomicRestrict hr')
      (holonomicRestrict hs) (holonomicRestrict hs₁) (holonomicComplexes Y'').ι e) :
    ∃ e, IsExchangeMap push pull star g' f' f g e :=
  let ⟨e, he⟩ := h
  ⟨e, P, Q, hP, hP', hP'', hQ, hQ', hQ'', q, p, γ, p₁, f₁, γ', h₁, h₂, h₃, h₄, h₅, h₆, hf, hf₁, hf',
    hc, hc', hg, hg', hp, hp₁, hr, hr', hs, hs₁, he⟩

end Exchange

end SatakeTheory.BaseChange
