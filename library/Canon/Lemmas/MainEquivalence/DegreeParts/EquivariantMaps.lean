import Canon.Lemmas.MainEquivalence.DegreeParts.FixedArrows

/-!
# Maps that respect actions

A group acts on objects of a category over functors that it indexes.  We name the maps between such
objects that respect the actions.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.1 and 2.4; Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Guillou,
Equivariant homotopy and cohomology (class notes), Definition 1.1.1.

## Main definitions

* `SatakeTheory.MainEquivalence.ActedObject.IsEquivariant`: maps that respect the actions.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence.ActedObject

variable {C D H : Type*} [Category* C] [Category* D] [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → D ⥤ D} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}

/-- A map between objects with actions **respects the actions**. -/
def IsEquivariant (c c' : ActedObject P hP) (θ : c.obj ⟶ c'.obj) : Prop :=
  ∀ σ, (c.move σ).hom ≫ (P σ).map θ = θ ≫ (c'.move σ).hom

variable {c c' c'' : ActedObject P hP} {θ : c.obj ⟶ c'.obj} {θ' : c'.obj ⟶ c''.obj}

theorem isEquivariant_id (c : ActedObject P hP) : IsEquivariant c c (𝟙 c.obj) := fun σ => by simp

theorem IsEquivariant.comp (h : IsEquivariant c c' θ) (h' : IsEquivariant c' c'' θ') :
    IsEquivariant c c'' (θ ≫ θ') := fun σ => by
  rw [Functor.map_comp, ← Category.assoc, h σ, Category.assoc, h' σ, Category.assoc]

theorem IsEquivariant.inv {θ : c.obj ≅ c'.obj} (h : IsEquivariant c c' θ.hom) :
    IsEquivariant c' c θ.inv := fun σ => by
  rw [← cancel_epi θ.hom, ← Category.assoc, ← h σ, Category.assoc, ← Functor.map_comp]
  simp

theorem IsEquivariant.map (h : IsEquivariant c c' θ) (t : C ⥤ D) (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) :
    IsEquivariant (c.map t (hQ := hQ) ht) (c'.map t (hQ := hQ) ht) (t.map θ) := fun σ => by
  have h₁ := Functor.congr_hom (ht σ) θ
  have h₂ := congrArg t.map (h σ)
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
  simp only [ActedObject.map, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← reassoc_of% h₂, h₁]
  simp

section Fixed

variable {A : Type*} [Category* A] {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s)

/-- Values of maps under a functor that the group fixes. -/
theorem isEquivariant_ofFixed {M N : A} (φ : M ⟶ N) :
    IsEquivariant (ofFixed (hP := hP) hs M) (ofFixed hs N) (s.map φ) := fun σ => by
  have h := Functor.congr_hom (hs σ) φ
  simp only [Functor.comp_map] at h
  simp [ofFixed, h]

/-- Images of values of a functor that the group fixes. -/
theorem isEquivariant_eqToHom_ofFixed (t : C ⥤ D) (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) {A' : Type*}
    [Category* A'] {s' : A' ⥤ D} (hs' : ∀ σ, s' ⋙ Q σ = s') {M : A} {M' : A'}
    (e : t.obj (s.obj M) = s'.obj M') :
    IsEquivariant ((ofFixed (hP := hP) hs M).map t (hQ := hQ) ht) (ofFixed hs' M') (eqToHom e) :=
  fun σ => by simp [ofFixed, ActedObject.map, eqToHom_map]

end Fixed

end SatakeTheory.MainEquivalence.ActedObject
