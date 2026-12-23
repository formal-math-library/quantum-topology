/-
The free monoid on the objects of a monoidal bicategory, and its tensor products.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.CompositeUnits
import Canon.Lemmas.RefinedNotions.SegalForm.FrontMiddle
import Canon.Lemmas.RefinedNotions.SegalForm.OverAssociahedron
import Canon.Lemmas.RefinedNotions.SegalForm.OverAxioms
import Canon.Lemmas.RefinedNotions.SegalForm.Restriction
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidAction

/-!
# Words in a monoidal bicategory

The words of objects of a monoidal bicategory `C` are a monoid, and so a tricategory in Segal form.
The tensor products `A₁ ⊗ (A₂ ⊗ (… ⊗ I))` of words are the values of a trifunctor from this monoid
to `C`. Its cells are given by recursion on the first word.

* `RefinedNotions.SegalForm.freeTrifunctor`: the trifunctor.
* `RefinedNotions.SegalForm.isEssSurjAt_freeTrifunctor`: its values are all objects of `C`.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

section General

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {c : 𝒯.Obj}

variable (c) in
/-- The words of 1-morphisms from an object to itself. -/
abbrev Word :=
  List (𝒯.Hom c c)

/-- The composite of a word of 1-morphisms. -/
def wordObj : Word c → 𝒯.Hom c c
  | [] => idObj 𝒯.id c
  | A :: g => compObj 𝒯.comp A (wordObj g)

/-- The comparison of the composites of two words with that of their concatenation. -/
def wordHom : ∀ g h : Word c, compObj 𝒯.comp (wordObj g) (wordObj h) ⟶ wordObj (g ++ h)
  | [], h => lApp 𝒯.leftUnitor (wordObj h)
  | A :: g, h =>
    assocApp 𝒯.associator A (wordObj g) (wordObj h) ≫ compHom 𝒯.comp (𝟙 A) (wordHom g h)

theorem isEquivalence_wordHom : ∀ g h : Word c, Bicategory.IsEquivalence (wordHom g h)
  | [], _ => isEquivalence_hom_app (𝒯.leftUnitor c c) _
  | A :: g, h => (isEquivalence_hom_app (𝒯.associator c c c c) ((A, wordObj g), wordObj h)).comp
      (isEquivalence_compHom 𝒯.comp (.id _) (isEquivalence_wordHom g h))

/-- The comparison of the composites of two words with that of their concatenation `p`. -/
def wordComp {g h p : Word c} (e : g ++ h = p) :
    Bicategory.Equivalence (compObj 𝒯.comp (wordObj g) (wordObj h)) (wordObj p) := by
  subst e
  exact equivalenceOf (wordHom g h) (isEquivalence_wordHom g h)

variable (A : 𝒯.Hom c c) {g h k gh hk p : Word c}

/-- The associativity cell of a letter and two words. -/
def letterAssoc (e : g ++ h = p) : AssocCell (f₀₁ := A) (f₁₂ := wordObj g) (f₂₃ := wordObj h)
    (f₀₂ := wordObj (A :: g)) (f₀₃ := wordObj (A :: p)) (𝟙 (wordObj (A :: g)))
    (wordComp (g := A :: g) (p := A :: p) (congrArg (List.cons A) e)).hom (wordComp e).hom
      (𝟙 (wordObj (A :: p))) := by
  subst e
  exact whiskerLeftIso _ (ρ_ _) ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso (compIdIso 𝒯.comp _ _).symm _

/-- The left unit cell of an identity and a 1-morphism. -/
def unitCell (f : 𝒯.Hom c c) : LeftCell (𝟙 (idObj 𝒯.id c)) (lApp 𝒯.leftUnitor f) :=
  whiskerRightIso (compIdIso 𝒯.comp _ _) _ ≪≫ λ_ _

/-- The associativity cells of words. -/
def wordAssoc (g : Word c) : ∀ {h k gh hk p : Word c} (e₁ : g ++ h = gh)
    (e₂ : gh ++ k = p) (e₃ : h ++ k = hk) (e₄ : g ++ hk = p), AssocCell (wordComp e₁).hom
      (wordComp e₂).hom (wordComp e₃).hom (wordComp e₄).hom :=
  g.rec (motive := fun g => ∀ {h k gh hk p : Word c} (e₁ : g ++ h = gh)
      (e₂ : gh ++ k = p) (e₃ : h ++ k = hk) (e₄ : g ++ hk = p), AssocCell (wordComp e₁).hom
        (wordComp e₂).hom (wordComp e₃).hom (wordComp e₄).hom)
    (fun e₁ _ e₃ e₄ => by
      subst e₁ e₄
      exact (exists_leftOver (.id _) (wordComp e₃).hom (unitCell _) (unitCell _)).choose)
    fun A g ih h k gh hk p e₁ e₂ e₃ e₄ => by
      subst e₁ e₄
      exact (exists_pentagonOver (.id _) (letterAssoc A rfl) (letterAssoc A rfl)
        (letterAssoc A (List.cons.inj e₂).2) (ih rfl (List.cons.inj e₂).2 e₃ rfl)).choose

theorem leftOver_wordAssoc (e : h ++ k = hk) :
    LeftOver (f₀₁ := wordObj h) (f₀₂ := wordObj hk) (χ₀₀₁ := lApp 𝒯.leftUnitor (wordObj h))
      (χ₀₀₂ := lApp 𝒯.leftUnitor (wordObj hk))
      (wordAssoc [] (h := h) (gh := h) (p := hk) rfl e e rfl) (unitCell _) (unitCell _) :=
  (exists_leftOver (.id _) (wordComp e).hom (unitCell _) (unitCell _)).choose_spec

theorem pentagonOver_letterAssoc (e₁ : g ++ h = gh) (e₂ : gh ++ k = p) (e₃ : h ++ k = hk)
    (e₄ : g ++ hk = p) :
    PentagonOver (letterAssoc A e₁) (letterAssoc A e₄) (letterAssoc A e₂)
      (wordAssoc (A :: g) (congrArg (List.cons A) e₁) (congrArg (List.cons A) e₂) e₃
        (congrArg (List.cons A) e₄)) (wordAssoc g e₁ e₂ e₃ e₄) := by
  subst e₁ e₄
  exact (exists_pentagonOver (.id _) (letterAssoc A rfl) (letterAssoc A rfl)
    (letterAssoc A e₂) (wordAssoc g rfl e₂ e₃ rfl)).choose_spec

end General

section Monoidal

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {ι : Type u₀}
  {c : (indiscreteTricategory ι C).Obj}

/-- The right unit cells of words. -/
def wordRight (g : Word c) : ∀ e : g ++ [] = g,
    RightCell (𝟙 (idObj (indiscreteTricategory ι C).id c)) (wordComp (g := g) (h := []) e).hom :=
  g.rec (motive := fun g => ∀ e : g ++ [] = g,
      RightCell (𝟙 (idObj (indiscreteTricategory ι C).id c)) (wordComp (g := g) (h := []) e).hom)
    (fun _ => (exists_middleOver (.id _) (unitCell (idObj _ c))).choose)
    fun A _ ih e => (exists_rightOver (.id _) (letterAssoc A (List.cons.inj e).2)
      (ih (List.cons.inj e).2)).choose

theorem rightOver_letterAssoc (A : (indiscreteTricategory ι C).Hom c c) {g : Word c}
    (e : g ++ [] = g) :
    RightOver (letterAssoc A e) (wordRight g e) (wordRight (A :: g) (congrArg (List.cons A) e)) :=
  (exists_rightOver (.id _) (letterAssoc A e) (wordRight g e)).choose_spec

/-- The middle unit cells lie over those of words. -/
theorem middleOver_wordAssoc (g : Word c) : ∀ {h p : Word c} (e : g ++ [] = g) (e₁ : g ++ h = p),
    MiddleOver (wordAssoc g (h := []) e e₁ (List.nil_append h) e₁) (unitCell _)
      (wordRight g e) := by
  induction g with
  | nil =>
    intro h p e e₁
    obtain rfl : h = p := e₁
    exact (exists_middleOver (.id _) (unitCell (idObj _ c))).choose_spec _ _
      (leftOver_wordAssoc (h := []) (k := h) rfl)
  | cons A g ih =>
    intro h p e e₁
    obtain rfl : A :: (g ++ h) = p := e₁
    intro _ _ x y
    exact MiddleOver.of_composite (.id _)
      (pentagonOver_letterAssoc A (List.cons.inj e).2 rfl rfl rfl) (ih (List.cons.inj e).2 rfl)
      (rightOver_letterAssoc A (List.cons.inj e).2) x y

/-- The pentagonator lies over the associativity cells of words. -/
theorem pentagonOver_wordAssoc (g : Word c) :
    ∀ {h k l gh hk kl ghk hkl p : Word c} (e₁ : g ++ h = gh)
      (e₂ : h ++ k = hk) (e₃ : k ++ l = kl) (e₄ : gh ++ k = ghk) (e₅ : g ++ hk = ghk)
      (e₆ : hk ++ l = hkl) (e₇ : h ++ kl = hkl) (e₈ : ghk ++ l = p) (e₉ : gh ++ kl = p)
      (e₁₀ : g ++ hkl = p), PentagonOver (wordAssoc g e₁ e₄ e₂ e₅) (wordAssoc g e₁ e₉ e₇ e₁₀)
        (wordAssoc g e₅ e₈ e₆ e₁₀) (wordAssoc gh e₄ e₈ e₃ e₉) (wordAssoc h e₂ e₆ e₃ e₇) := by
  induction g with
  | nil =>
    intro h k l gh hk kl ghk hkl p e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    obtain rfl : h = gh := e₁
    obtain rfl : hk = ghk := e₅
    obtain rfl : hkl = p := e₁₀
    intro _ _ _ _ x y z w
    exact PentagonOver.of_left (.id _) _ (leftOver_wordAssoc e₂) (leftOver_wordAssoc e₇)
      (leftOver_wordAssoc e₆) x y z w
  | cons A g ih =>
    intro h k l gh hk kl ghk hkl p e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    obtain rfl : A :: (g ++ h) = gh := e₁
    obtain rfl : A :: (g ++ hk) = ghk := e₅
    obtain rfl : A :: (g ++ hkl) = p := e₁₀
    have e₄' := (List.cons.inj e₄).2
    have e₈' := (List.cons.inj e₈).2
    have e₉' := (List.cons.inj e₉).2
    intro _ _ _ _ x y z w
    exact PentagonOver.of_faces (.id _) (pentagonOver_letterAssoc A rfl e₄' e₂ rfl)
      (pentagonOver_letterAssoc A rfl e₉' e₇ rfl) (pentagonOver_letterAssoc A rfl e₈' e₆ rfl)
      (pentagonOver_letterAssoc A e₄' e₈' e₃ e₉') (ih rfl e₂ e₃ e₄' rfl e₆ e₇ e₈' e₉' rfl) x y z w

variable (c) in
/-- The free monoid on the objects of a monoidal bicategory acts by tensor products. -/
def freeAction : MonoidAction (FreeMonoid ((indiscreteTricategory ι C).Hom c c)) c where
  F g := wordObj g.toList
  χ e := wordComp e
  ι {i} e := by
    subst e
    exact equivalenceOf (𝟙 _) (.id _)
  ω {g _ _ _ _ _} e₁ e₂ e₃ e₄ := wordAssoc g.toList e₁ e₂ e₃ e₄
  γ {i g} e e₁ := by
    subst e
    exact unitCell _
  δ {i g} e e₁ := by
    subst e
    exact wordRight g.toList e₁
  hta1 {g _ _ _ _ _ _ _ _ _} e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ :=
    (pentagonOver_wordAssoc g.toList e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀).hta1
  hta2 {g h i p} e e₁ e₂ e₃ := by
    subst e
    exact (middleOver_wordAssoc g.toList e₁ e₃).hta2

variable (C c) in
/-- The trifunctor to a monoidal bicategory from the free monoid on its objects. -/
def freeTrifunctor : Trifunctor (Cocycle.diagram (monoidNerve (FreeMonoid M)))
    (indiscreteTricategory ι C) :=
  (freeAction c).toTrifunctor

/-- Every object is, up to equivalence, the value of a word with one letter. -/
theorem isEssSurjAt_freeTrifunctor : IsEssSurjAt (freeTrifunctor C c) ⟨⟩ := fun A =>
  ⟨⟨⟨string₁ (FreeMonoid.of A)⟩⟩, C.tensorUnit.rightUnitor.inv.app A,
    isEquivalence_hom_app C.tensorUnit.rightUnitor.symm A⟩

end Monoidal

end RefinedNotions.SegalForm
