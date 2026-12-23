import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantMaps

/-!
# Groups that act by identifications

A group acts on an object over functors that keep this object.  If it acts by identifications, then
it does so on images of the object, and all identifications of such objects respect the actions.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.4 and Lemma 3.5.

## Main definition and result

* `SatakeTheory.MainEquivalence.ActedObject.IsFixed`: actions by identifications.
* `SatakeTheory.MainEquivalence.ActedObject.IsFixed.isEquivariant_eqToHom`: identifications respect
  them.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence.ActedObject

variable {C D H : Type*} [Category* C] [Category* D] [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → D ⥤ D} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}

/-- A group acts by identifications. -/
def IsFixed (c : ActedObject P hP) : Prop := ∀ σ, ∃ h, (c.move σ).hom = eqToHom h

variable {c c' : ActedObject P hP}

theorem IsFixed.map (h : c.IsFixed) (t : C ⥤ D) (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) :
    (c.map t (hQ := hQ) ht).IsFixed := fun σ => by
  obtain ⟨h, e⟩ := h σ
  exact ⟨(congrArg t.obj h).trans (Functor.congr_obj (ht σ) c.obj), by
    simp [ActedObject.map, e, eqToHom_map]⟩

theorem isFixed_ofFixed {A : Type*} [Category* A] {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) (M : A) :
    (ofFixed (hP := hP) hs M).IsFixed := fun σ => ⟨(Functor.congr_obj (hs σ) M).symm, rfl⟩

/-- Identifications respect such actions. -/
theorem IsFixed.isEquivariant_eqToHom (hc : c.IsFixed) (hc' : c'.IsFixed) (h : c.obj = c'.obj) :
    IsEquivariant c c' (eqToHom h) := fun σ => by
  obtain ⟨h₁, e₁⟩ := hc σ
  obtain ⟨h₂, e₂⟩ := hc' σ
  rw [e₁, e₂, eqToHom_map, eqToHom_trans, eqToHom_trans]

end SatakeTheory.MainEquivalence.ActedObject
