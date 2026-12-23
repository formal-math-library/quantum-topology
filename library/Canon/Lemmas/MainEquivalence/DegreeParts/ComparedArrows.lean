import Canon.Lemmas.MainEquivalence.DegreeParts.ChangedArrows
import Canon.Lemmas.MainEquivalence.DegreeParts.CouniversalActions

/-!
# Arrows compared with couniversal arrows

Let `β : K y ⟶ O` and `w : F x ⟶ O` be arrows from the values of two functors.  An arrow `ω` from
an image of `x` to one of `y` compares them when `w` is `ω` followed by `β`.  Squares of functors
keep this, and `ω` is invariant under a group when `w` and `β` are and `β` is couniversal.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.40.

## Main results

* `MainEquivalence.map_comp_squareArrow`: squares keep such arrows.
* `MainEquivalence.isInvariant_of_map_comp`: invariance.
-/

open CategoryTheory SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {A A' B B' C C' D D' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* C] [Category* C'] [Category* D] [Category* D'] {F : A ⥤ A'} {G : B ⥤ B'} {K : C ⥤ C'}
  {H : D ⥤ D'} {t : A ⥤ B} {t' : A' ⥤ B'} {s : C ⥤ B} {s' : C' ⥤ B'} {d : B ⥤ D} {d' : B' ⥤ D'}
  {a : A ⥤ D} {a' : A' ⥤ D'} {c : C ⥤ D} {c' : C' ⥤ D'} {O : A'} {O₁ : B'} {O₂ : C'} {O₃ : D'}
  {x : A} {y : C}

/-- **Couniversal arrows after an isomorphism.** -/
theorem bijective_squareArrow {e : F ⋙ t' = t ⋙ G} (hO : t'.obj O = O₁) {w : F.obj x ⟶ O}
    (h : ∀ N, Function.Bijective fun u : N ⟶ t.obj x =>
      G.map u ≫ eqToHom (Functor.congr_obj e x).symm ≫ t'.map w) (N : B) :
    Function.Bijective fun u : N ⟶ t.obj x => G.map u ≫ squareArrow e hO w := by
  subst hO
  simpa [squareArrow] using h N

/-- **Arrows that two arrows from the values of functors compare** stay such in squares. -/
theorem map_comp_squareArrow (et : F ⋙ t' = t ⋙ G) (ht : t'.obj O = O₁) {w : F.obj x ⟶ O}
    (es : K ⋙ s' = s ⋙ G) (hs : s'.obj O₂ = O₁) {β : K.obj y ⟶ O₂} {ω : t.obj x ⟶ s.obj y}
    (h : G.map ω ≫ squareArrow es hs β = squareArrow et ht w) (ed : G ⋙ d' = d ⋙ H)
    (hd : d'.obj O₁ = O₃) (ha : t ⋙ d = a) (ha' : t' ⋙ d' = a') (hc : s ⋙ d = c)
    (hc' : s' ⋙ d' = c') (ea : F ⋙ a' = a ⋙ H) (hO : a'.obj O = O₃) (ec : K ⋙ c' = c ⋙ H)
    (hO' : c'.obj O₂ = O₃) :
    H.map (restrictBetween d ha hc ω) ≫ squareArrow ec hO' β = squareArrow ea hO w := by
  have h₁ := congrArg (squareArrow ed hd) h
  rw [squareArrow_comp, squareArrow_squareArrow es hs ed hd hc hc' ec hO',
    squareArrow_squareArrow et ht ed hd ha ha' ea hO] at h₁
  rw [restrictBetween, Functor.map_comp, Category.assoc, restrictArrow, Functor.map_comp,
    Category.assoc, h₁, ← Category.assoc, ← Functor.map_comp]
  simp

/-- **Arrows compared with a couniversal one are invariant** when the arrow that they compare is. -/
theorem isInvariant_of_map_comp {L : Type*} [Group L] {P : L → A ⥤ A} {P' : L → A' ⥤ A'}
    {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} (m : ActedObject P hP) {Q : L → B ⥤ B} {Q' : L → B' ⥤ B'}
    {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} (et : F ⋙ t' = t ⋙ G) (ht : t'.obj O = O₁)
    {w : F.obj m.obj ⟶ O} (es : K ⋙ s' = s ⋙ G) (hs : s'.obj O₂ = O₁) {β : K.obj y ⟶ O₂}
    {ω : t.obj m.obj ⟶ s.obj y} (h : G.map ω ≫ squareArrow es hs β = squareArrow et ht w)
    (hβ : Function.Injective fun u : t.obj m.obj ⟶ s.obj y => G.map u ≫ squareArrow es hs β)
    (eP : ∀ σ, F ⋙ P' σ = P σ ⋙ F) (hO : ∀ σ, (P' σ).obj O = O)
    (hm : ∀ σ, F.map (m.move σ).hom ≫ squareArrow (eP σ) (hO σ) w = w)
    (eQ : ∀ σ, G ⋙ Q' σ = Q σ ⋙ G) (hO₁ : ∀ σ, (Q' σ).obj O₁ = O₁)
    (ht' : ∀ σ, P σ ⋙ t = t ⋙ Q σ) (ht'' : ∀ σ, P' σ ⋙ t' = t' ⋙ Q' σ)
    (hsQ : ∀ σ, s ⋙ Q σ = s) (hsQ' : ∀ σ, s' ⋙ Q' σ = s') :
    ((m.map t (hQ := hQ) ht').onArrows hsQ).IsInvariant ω := fun σ => by
  refine hβ ?_
  have e : F ⋙ P' σ ⋙ t' = (P σ ⋙ t) ⋙ G := by
    rw [← Functor.assoc, eP, Functor.assoc, et, ← Functor.assoc]
  have h₁ := map_comp_squareArrow et ht es hs h (eQ σ) (hO₁ σ) (ht' σ).symm (ht'' σ).symm (hsQ σ)
    (hsQ' σ) e (by rw [Functor.comp_obj, hO, ht]) es hs
  have h₂ := squareArrow_squareArrow (eP σ) (hO σ) et ht rfl rfl e
    (by rw [Functor.comp_obj, hO, ht]) w
  have h₃ := congrArg (squareArrow et ht) (hm σ)
  rw [squareArrow_comp, h₂] at h₃
  simp only [eqToHom_refl] at h₃
  refine Eq.trans ?_ (h₃.trans h.symm)
  rw [← h₁]
  simp [ActedObject.onArrows, ActedObject.map, restrictBetween]

end MainEquivalence
