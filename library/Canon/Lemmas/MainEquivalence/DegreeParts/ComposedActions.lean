import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantMaps

/-!
# Images of objects with actions under composites

A group acts on an object of a category, and functors respect the action.  The images of the object
under two functors with the same composite agree, with their actions.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.4 and Lemma 3.5.

## Main results

* `SatakeTheory.MainEquivalence.ActedObject.isEquivariant_eqToHom_map`: composites.
* `SatakeTheory.MainEquivalence.ActedObject.isEquivariant_eqToHom_square`: squares.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence.ActedObject

variable {A B C D E H : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
  [Group H] {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {O : H → D ⥤ D}
  {hO : ∀ σ τ, O τ ⋙ O σ = O (σ * τ)} {Q : H → E ⥤ E} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}
  {t : C ⥤ D} (ht : ∀ σ, P σ ⋙ t = t ⋙ O σ)

section

variable (M : ActedObject P hP) {r : D ⥤ E} (hr : ∀ σ, O σ ⋙ r = r ⋙ Q σ)

/-- Images under composites. -/
theorem isEquivariant_eqToHom_map {p : C ⥤ E} (hp : ∀ σ, P σ ⋙ p = p ⋙ Q σ) (h : p = t ⋙ r) :
    (M.map p (hQ := hQ) hp).IsEquivariant ((M.map t (hQ := hO) ht).map r (hQ := hQ) hr)
      (eqToHom (Functor.congr_obj h M.obj)) := fun σ => by
  subst h
  simp [map, eqToHom_map]

variable {R : H → B ⥤ B} {hR : ∀ σ τ, R τ ⋙ R σ = R (σ * τ)} {t' : C ⥤ B}
  (ht' : ∀ σ, P σ ⋙ t' = t' ⋙ R σ) {r' : B ⥤ E} (hr' : ∀ σ, R σ ⋙ r' = r' ⋙ Q σ)

/-- Images in a square. -/
theorem isEquivariant_eqToHom_square (h : t ⋙ r = t' ⋙ r') :
    ((M.map t (hQ := hO) ht).map r (hQ := hQ) hr).IsEquivariant
      ((M.map t' (hQ := hR) ht').map r' (hQ := hQ) hr')
        (eqToHom (Functor.congr_obj h M.obj)) := fun σ => by
  have h₁ := Functor.congr_hom h (M.move σ).hom
  simp only [Functor.comp_map] at h₁
  simp [map, eqToHom_map, h₁]

/-- **Images in a square** are isomorphic. -/
theorem exists_iso_square (h : t ⋙ r = t' ⋙ r') :
    ∃ i : ((M.map t (hQ := hO) ht).map r (hQ := hQ) hr).obj ≅
      ((M.map t' (hQ := hR) ht').map r' (hQ := hQ) hr').obj, IsEquivariant _ _ i.hom :=
  ⟨eqToIso (Functor.congr_obj h M.obj), M.isEquivariant_eqToHom_square ht hr ht' hr' h⟩

end

variable {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) {r : B ⥤ D} (hr : ∀ σ, r ⋙ O σ = r) {X : A} {Y : B}

theorem isEquivariant_eqToHom_ofFixed_map (h : r.obj Y = t.obj (s.obj X)) :
    (ofFixed (hP := hO) hr Y).IsEquivariant ((ofFixed (hP := hP) hs X).map t (hQ := hO) ht)
      (eqToHom h) := fun σ => by simp [ofFixed, map, eqToHom_map]

/-- **Images of values of a functor that the group fixes** are values of such functors. -/
theorem exists_iso_ofFixed (h : t.obj (s.obj X) = r.obj Y) :
    ∃ i : ((ofFixed (hP := hP) hs X).map t (hQ := hO) ht).obj ≅ (ofFixed (hP := hO) hr Y).obj,
      IsEquivariant _ _ i.hom :=
  ⟨eqToIso h, isEquivariant_eqToHom_ofFixed hs t ht hr h⟩

end SatakeTheory.MainEquivalence.ActedObject
