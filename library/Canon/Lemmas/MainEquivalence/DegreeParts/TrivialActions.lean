import Canon.Lemmas.MainEquivalence.DegreeParts.FixedArrows

/-!
# Actions that a functor makes trivial

A group acts on an object over functors.  If a functor takes the isomorphisms of this action to
identities, then the same holds for the images of the object.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.4 and Lemma 3.5.

## Main result

* `SatakeTheory.MainEquivalence.ActedObject.exists_map_move_eq`: images.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

/-- Arrows that a functor takes to identities, and composites with this functor. -/
theorem exists_map_eq_eqToHom_of_comp {F : B ⥤ C} {G : C ⥤ D} {T : B ⥤ D} (h : F ⋙ G = T)
    {X Y : B} {f : X ⟶ Y} (hf : ∃ h, F.map f = eqToHom h) : ∃ h, T.map f = eqToHom h := by
  subst h
  obtain ⟨h, hf⟩ := hf
  exact ⟨congrArg G.obj h, (congrArg (fun x => G.map x) hf).trans (eqToHom_map _ _)⟩

/-- Functors take identities to identities. -/
theorem exists_map_eq_eqToHom_of_eq (F : B ⥤ C) {X Y : B} {f : X ⟶ Y} {h : X = Y}
    (hf : f = eqToHom h) : ∃ h, F.map f = eqToHom h :=
  ⟨congrArg F.obj h, (congrArg (fun x => F.map x) hf).trans (eqToHom_map F h)⟩

namespace ActedObject

variable {H : Type*} [Group H] {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}

/-- **Functors that make an action trivial** do so for the images of the object. -/
theorem exists_map_move_eq (c : ActedObject P hP) {t : C ⥤ B} {Q : H → B ⥤ B}
    {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) {E : B ⥤ D} {F : C ⥤ D}
    (hF : t ⋙ E = F) {σ : H} (h : ∃ h, F.map (c.move σ).hom = eqToHom h) :
    ∃ h, E.map ((c.map t (hQ := hQ) ht).move σ).hom = eqToHom h := by
  subst hF
  obtain ⟨h, h'⟩ := h
  rw [Functor.comp_map] at h'
  exact ⟨h.trans (congrArg E.obj (Functor.congr_obj (ht σ) c.obj)), by
    simp [map, h', eqToHom_map]⟩

/-- Functors keep trivial actions. -/
theorem exists_map_move_eq_of_eq {t : B ⥤ C} {ht : ∀ σ, t ⋙ P σ = t} {M : B}
    {c : ActedObject P hP} (hc : c = ofFixed ht M) (E : C ⥤ D) (σ : H) :
    ∃ h, E.map (c.move σ).hom = eqToHom h := by
  subst hc
  exact exists_map_eq_eqToHom_of_eq E (h := (Functor.congr_obj (ht σ) M).symm) rfl

end ActedObject

end SatakeTheory.MainEquivalence
