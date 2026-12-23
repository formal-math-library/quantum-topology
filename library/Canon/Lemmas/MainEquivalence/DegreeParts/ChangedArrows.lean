import Canon.Lemmas.MainEquivalence.DegreeParts.CofanRestrict
import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Images of arrows between values of functors

The image under a functor of an arrow between values of two functors is an arrow between values of
two others, when the functors form strict squares.  Images of invariant arrows are invariant, and
coproducts have coproducts as images.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.4 and Lemma 3.5.

## Main definitions and results

* `MainEquivalence.changeArrow`: the image of an arrow.
* `MainEquivalence.isInvariant_changeArrow`: invariant arrows.
* `MainEquivalence.restrictArrow_changeArrow`: restrictions.
* `MainEquivalence.nonempty_isColimit_of_eq`: coproducts of equal objects.
-/

open CategoryTheory CategoryTheory.Limits SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {A B C Y Z C₁ : Type*} [Category* A] [Category* B] [Category* C] [Category* Y]
  [Category* Z] [Category* C₁] {t : A ⥤ B} {s : C ⥤ B} (E : B ⥤ Z) {t₁ : A ⥤ Y} {t₂ : Y ⥤ Z}
  {s₁ : C ⥤ C₁} {s₂ : C₁ ⥤ Z} (ht : t ⋙ E = t₁ ⋙ t₂) (hs : s ⋙ E = s₁ ⋙ s₂) {x : A} {y : C}

/-- The image of an arrow between values of functors, as one between values of other functors. -/
def changeArrow (ω : t.obj x ⟶ s.obj y) : t₂.obj (t₁.obj x) ⟶ s₂.obj (s₁.obj y) :=
  eqToHom (Functor.congr_obj ht x).symm ≫ E.map ω ≫ eqToHom (Functor.congr_obj hs y)

/-- **Images of invariant arrows are invariant.** -/
theorem isInvariant_changeArrow {L : Type*} [Group L] {P : L → A ⥤ A}
    {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} (m : ActedObject P hP) {Q : L → B ⥤ B}
    {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} (htQ : ∀ σ, P σ ⋙ t = t ⋙ Q σ) (hsQ : ∀ σ, s ⋙ Q σ = s)
    {ω : t.obj m.obj ⟶ s.obj y} (hω : ((m.map t (hQ := hQ) htQ).onArrows hsQ).IsInvariant ω)
    {P₁ : L → Y ⥤ Y} {hP₁ : ∀ σ τ, P₁ τ ⋙ P₁ σ = P₁ (σ * τ)} (h₁ : ∀ σ, P σ ⋙ t₁ = t₁ ⋙ P₁ σ)
    {Q₁ : L → Z ⥤ Z} {hQ₁ : ∀ σ τ, Q₁ τ ⋙ Q₁ σ = Q₁ (σ * τ)} (h₂ : ∀ σ, P₁ σ ⋙ t₂ = t₂ ⋙ Q₁ σ)
    (hE : ∀ σ, Q σ ⋙ E = E ⋙ Q₁ σ) (h₃ : ∀ σ, s₂ ⋙ Q₁ σ = s₂) :
    (((m.map t₁ (hQ := hP₁) h₁).map t₂ (hQ := hQ₁) h₂).onArrows h₃).IsInvariant
      (changeArrow E ht hs ω) := fun σ => by
  have h := congrArg E.map (hω σ)
  have e₁ := Functor.congr_hom (hE σ) ω
  have e₂ := Functor.congr_hom ht (m.move σ).hom
  simp only [Functor.comp_map] at e₁ e₂
  simp only [ActedObject.onArrows, ActedObject.map, restrictArrow, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map, Category.assoc, e₁, e₂] at h
  refine Eq.trans ?_ (congrArg (fun z => eqToHom (Functor.congr_obj ht m.obj).symm ≫ z ≫
    eqToHom (Functor.congr_obj hs y)) h)
  simp only [ActedObject.onArrows, ActedObject.map, restrictArrow, Iso.trans_hom, changeArrow,
    Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map, Category.assoc]
  simp

/-- Coproducts of equal objects. -/
theorem nonempty_isColimit_of_eq {L U : Type*} [Category* U] {b b' : U} (hb : b = b') {e e' : L → U}
    (he : ∀ l, e' l = e l) {a : ∀ l, e l ⟶ b} {a' : ∀ l, e' l ⟶ b'} (h : IsColimit (Cofan.mk b a))
    (ha : ∀ l, eqToHom (he l) ≫ a l ≫ eqToHom hb = a' l) :
    Nonempty (IsColimit (Cofan.mk b' a')) := by
  subst hb
  exact nonempty_isColimit_of_injective (ν := id) Function.injective_id h
    (fun l hl => (hl ⟨l, rfl⟩).elim) (fun l => eqToIso (he l)) (by simpa using ha)

/-- The restriction of an arrow between values of functors, as one between values of their
restrictions. -/
def restrictBetween {U : Type*} [Category* U] (d : B ⥤ U) {a : A ⥤ U} (ha : t ⋙ d = a) {ρ : C ⥤ U}
    (hd : s ⋙ d = ρ) (ω : t.obj x ⟶ s.obj y) : a.obj x ⟶ ρ.obj y :=
  eqToHom (Functor.congr_obj ha x).symm ≫ restrictArrow d hd ω

/-- **Restrictions of changed arrows** are images of restrictions. -/
theorem restrictArrow_changeArrow {U V : Type*} [Category* U] [Category* V] {d : B ⥤ U} {ρ : C ⥤ U}
    (hd : s ⋙ d = ρ) {a : A ⥤ U} (ha : t ⋙ d = a) (T : U ⥤ V) {σ : Z ⥤ V} (hσ : d ⋙ T = E ⋙ σ)
    {j : C₁ ⥤ V} (hj : s₂ ⋙ σ = j) (hT : ρ ⋙ T = s₁ ⋙ j)
    (h : σ.obj (t₂.obj (t₁.obj x)) = T.obj (a.obj x)) (ω : t.obj x ⟶ s.obj y) :
    restrictArrow σ hj (changeArrow E ht hs ω) =
      eqToHom h ≫ T.map (restrictBetween d ha hd ω) ≫ eqToHom (Functor.congr_obj hT y) := by
  have h₁ := Functor.congr_hom hσ ω
  simp only [Functor.comp_map] at h₁
  simp [restrictArrow, restrictBetween, changeArrow, eqToHom_map, h₁]

end MainEquivalence
