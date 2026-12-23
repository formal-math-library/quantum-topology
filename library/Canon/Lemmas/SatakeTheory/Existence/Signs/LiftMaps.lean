import Mathlib.CategoryTheory.Elements

/-!
# Maps between two lifts of one functor

Let maps of a category factor uniquely as soon as they do so below, as those of chains of
modifications with square roots do over the chains.  The maps between two lifts over a
transformation below form a functor of sets, and over an isomorphism below each of its elements is
an isomorphism that carries the maps of the one lift to those of the other.

## Main definitions and results

* `SatakeTheory.LiftMap e`: the maps over a transformation, with their images
  `SatakeTheory.LiftMap.map`.
* `SatakeTheory.liftMaps`: the functor.
* `SatakeTheory.existsUnique_map_of_liftMap`: maps of elements.
-/

universe w

open CategoryTheory

namespace SatakeTheory

variable {R C D : Type*} [Category.{w} R] [Category* C] [Category* D]

/-- Maps factor uniquely as soon as they do so below. -/
def FactorsUniquely (q : R ⥤ C) : Prop :=
  ∀ ⦃a b c : R⦄ (m : a ⟶ b) (l : a ⟶ c) (g : q.obj b ⟶ q.obj c), q.map m ≫ g = q.map l →
    ∃! χ : b ⟶ c, q.map χ = g ∧ m ≫ χ = l

variable {q : R ⥤ C} {K T : D ⥤ R} (e : K ⋙ q ⟶ T ⋙ q)

/-- The maps from the one lift to the other over the transformation below. -/
def LiftMap (d : D) : Type w :=
  {s : K.obj d ⟶ T.obj d // q.map s = e.app d}

/-- A map over an isomorphism is an isomorphism. -/
theorem FactorsUniquely.isIso (hq : FactorsUniquely q) {a b : R} (s : a ⟶ b) [IsIso (q.map s)] :
    IsIso s := by
  obtain ⟨t, ⟨ht, hst⟩, -⟩ := hq s (𝟙 a) (inv (q.map s)) (by rw [IsIso.hom_inv_id, q.map_id])
  refine ⟨t, hst, ?_⟩
  obtain ⟨r, -, hr⟩ := hq s s (𝟙 _) (Category.comp_id _)
  refine (hr (t ≫ s) ⟨?_, by rw [← Category.assoc, hst, Category.id_comp]⟩).trans
    (hr (𝟙 b) ⟨q.map_id b, Category.comp_id s⟩).symm
  rw [q.map_comp, ht, IsIso.inv_hom_id]

namespace LiftMap

variable {e}

theorem isIso (hq : FactorsUniquely q) [IsIso e] {d : D} (s : LiftMap e d) : IsIso s.1 := by
  have : IsIso (q.map s.1) := by
    rw [s.2]
    exact inferInstanceAs (IsIso (e.app d))
  exact hq.isIso s.1

theorem existsUnique_map (hq : FactorsUniquely q) {d d' : D} (s : LiftMap e d) (φ : d ⟶ d') :
    ∃! t : LiftMap e d', K.map φ ≫ t.1 = s.1 ≫ T.map φ := by
  obtain ⟨t, ⟨h, h'⟩, ht⟩ := hq (K.map φ) (s.1 ≫ T.map φ) (e.app d') (by
    rw [q.map_comp, s.2]
    exact e.naturality φ)
  exact ⟨⟨t, h⟩, h', fun t' h'' => Subtype.ext (ht t'.1 ⟨t'.2, h''⟩)⟩

/-- The image along a map. -/
noncomputable def map (hq : FactorsUniquely q) {d d' : D} (s : LiftMap e d) (φ : d ⟶ d') :
    LiftMap e d' :=
  (s.existsUnique_map hq φ).choose

variable (hq : FactorsUniquely q) {d d' d'' : D} (s : LiftMap e d) (φ : d ⟶ d') (ψ : d' ⟶ d'')

theorem comp_map : K.map φ ≫ (s.map hq φ).1 = s.1 ≫ T.map φ :=
  (s.existsUnique_map hq φ).choose_spec.1

theorem eq_map {t : LiftMap e d'} (h : K.map φ ≫ t.1 = s.1 ≫ T.map φ) : t = s.map hq φ :=
  (s.existsUnique_map hq φ).choose_spec.2 t h

end LiftMap

/-- **The maps between two lifts**, as a functor of sets. -/
noncomputable def liftMaps (hq : FactorsUniquely q) : D ⥤ Type w where
  obj d := LiftMap e d
  map φ := TypeCat.ofHom fun s => s.map hq φ
  map_id d := ConcreteCategory.hom_ext _ _ fun s => (s.eq_map hq (𝟙 d) (by simp)).symm
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun s => (s.eq_map hq (φ ≫ ψ) (by
    rw [K.map_comp, T.map_comp, Category.assoc]
    exact (congrArg (K.map φ ≫ ·) ((s.map hq φ).comp_map hq ψ)).trans (by
      rw [← Category.assoc, s.comp_map hq φ, Category.assoc]))).symm

/-- **Maps of elements are maps below**: over an isomorphism below a map between the images of two
elements that comes from below is that of exactly one map of the second lift. -/
theorem existsUnique_map_of_liftMap (hq : FactorsUniquely q) [IsIso e] {d d' : D} (s : LiftMap e d)
    (t : LiftMap e d') (m : K.obj d ⟶ K.obj d') (g : q.obj (T.obj d) ⟶ q.obj (T.obj d'))
    (hm : q.map m ≫ e.app d' = e.app d ≫ g) :
    ∃! φ : T.obj d ⟶ T.obj d', q.map φ = g ∧ m ≫ t.1 = s.1 ≫ φ := by
  have := s.isIso hq
  refine ⟨inv s.1 ≫ m ≫ t.1, ⟨?_, by rw [IsIso.hom_inv_id_assoc]⟩, fun φ h => ?_⟩
  · rw [q.map_comp, q.map_comp, q.map_inv, t.2, IsIso.inv_comp_eq, s.2]
    exact hm
  · rw [h.2, IsIso.inv_hom_id_assoc]

end SatakeTheory
