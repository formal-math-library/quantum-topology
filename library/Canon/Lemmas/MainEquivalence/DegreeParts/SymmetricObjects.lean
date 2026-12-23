import Canon.Lemmas.MainEquivalence.DegreeParts.PieceSums

/-!
# Objects with an action over a group of functors

A group `H` acts on a category by functors `P σ`, and on an object over them.  Then it acts on the
arrows from this object to the values of a functor that all `P σ` fix.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.1, 2.4 and Lemma 3.5; Vistoli, Notes on Grothendieck topologies, fibered categories and descent
theory, arXiv:math/0412512; Nikolaus, Scholze, On topological cyclic homology, arXiv:1707.01799.

## Main definitions

* `SatakeTheory.MainEquivalence.ActedObject`: objects with an action, and their images
  `ActedObject.map`.
* `ActedObject.onArrows`: the action on arrows.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {H : Type*} [Group H]

/-- **An object with an action** over functors that a group indexes: isomorphisms with its images
under these functors, which compose. -/
structure ActedObject (P : H → C ⥤ C) (hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)) where
  /-- The object. -/
  obj : C
  /-- The action. -/
  move (σ : H) : obj ≅ (P σ).obj obj
  move_mul (σ τ : H) :
    (move (σ * τ)).hom = (move σ).hom ≫ restrictArrow (P σ) (hP σ τ) (move τ).hom

theorem restrictArrow_restrictArrow {D : Type*} [Category* D] {s : A ⥤ B}
    {σ : B ⥤ C} {j : A ⥤ C} (h : s ⋙ σ = j) {τ : C ⥤ D} {i : A ⥤ D} (h' : j ⋙ τ = i) {ρ : B ⥤ D}
    (hρ : σ ⋙ τ = ρ) (h'' : s ⋙ ρ = i) {F : B} {G : A} (η : F ⟶ s.obj G) :
    restrictArrow τ h' (restrictArrow σ h η) =
      eqToHom (CategoryTheory.Functor.congr_obj hρ F) ≫ restrictArrow ρ h'' η := by
  subst h h' hρ
  simp [restrictArrow]

namespace ActedObject

variable {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} (c : ActedObject P hP)

/-- The action on arrows to values of a functor that the group fixes. -/
def onArrows {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) : ArrowAction s c.obj H where
  act σ _ x := (c.move σ).hom ≫ restrictArrow (P σ) (hs σ) x
  act_comp σ _ _ x φ := by rw [restrictArrow_comp, Category.assoc]
  act_mul σ τ _ x := by
    have h : restrictArrow (P σ) (hs σ) ((c.move τ).hom ≫ restrictArrow (P τ) (hs τ) x) =
        restrictArrow (P σ) (hP σ τ) (c.move τ).hom ≫ restrictArrow (P (σ * τ)) (hs _) x := by
      have := restrictArrow_restrictArrow (hs τ) (hs σ) (hP σ τ) (hs _) x
      simp only [restrictArrow, Functor.map_comp, Category.assoc] at this ⊢
      rw [this]
    rw [h, c.move_mul, Category.assoc]

/-- The image of an object with an action. -/
def map (t : C ⥤ B) {Q : H → B ⥤ B} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}
    (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) : ActedObject Q hQ where
  obj := t.obj c.obj
  move σ := t.mapIso (c.move σ) ≪≫ eqToIso (Functor.congr_obj (ht σ) c.obj)
  move_mul σ τ := by
    have h := Functor.congr_hom (ht σ) (c.move τ).hom
    simp only [Functor.comp_obj, Functor.comp_map] at h
    simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, restrictArrow, c.move_mul,
      Functor.map_comp, eqToHom_map, Category.assoc, h]
    simp

/-- Images of invariant arrows. -/
theorem map_isInvariant (t : C ⥤ B) {Q : H → B ⥤ B} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}
    (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) {s' : A ⥤ B}
    (h : s ⋙ t = s') (hs' : ∀ σ, s' ⋙ Q σ = s') (hF : t.Faithful) {X : A} (x : c.obj ⟶ s.obj X) :
    ((c.map t (hQ := hQ) ht).onArrows hs').IsInvariant (restrictArrow t h x) ↔
      (c.onArrows hs).IsInvariant x := by
  refine forall_congr' fun σ => ?_
  have key : ((c.map t (hQ := hQ) ht).onArrows hs').act σ (restrictArrow t h x) =
      restrictArrow t h ((c.onArrows hs).act σ x) := by
    subst h
    have h₁ := Functor.congr_hom (ht σ) x
    simp only [Functor.comp_obj, Functor.comp_map] at h₁
    simp only [onArrows, map, restrictArrow, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
      Functor.map_comp, eqToHom_map, Category.assoc, h₁]
    simp
  rw [key]
  refine ⟨fun h' => t.map_injective ?_, fun h' => by rw [h']⟩
  subst h
  exact (cancel_mono _).1 h'

end ActedObject

end SatakeTheory.MainEquivalence
