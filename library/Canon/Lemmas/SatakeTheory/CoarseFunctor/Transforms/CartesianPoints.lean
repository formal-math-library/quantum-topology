import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Gluing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifts

/-!
# Base changes of fully faithful morphisms of prestacks

Points of a fibre product of prestacks in groupoids are pairs of points, and morphisms are pairs of
morphisms.  So a base change of a fully faithful morphism is fully faithful, and its image is the
inverse image.

## Main results

* `SatakeTheory.Transforms.IsCartesian.exists_obj`, `SatakeTheory.Transforms.IsCartesian.exists_map`
* `SatakeTheory.Transforms.IsCartesian.range_obj`
* `SatakeTheory.Transforms.IsCartesian.bijective_map`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SSet

namespace SatakeTheory.Transforms

/-- Morphisms are determined by the edges of the nerve. -/
theorem eq_of_mk₁_eq {C : Type*} [Category* C] {x y : C} {g g' : x ⟶ y}
    (h : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') : g = g' := by
  rw [← nerve.homEquiv_edgeMk g, ← nerve.homEquiv_edgeMk g']
  exact congrArg nerve.homEquiv (Edge.ext h)

namespace IsCartesian

variable {k : Type u} [CommRing k] {X Y P W : ClassicalPrestack k}
  {t : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {a : W.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsCartesian t a f s)

include h

theorem comp_eq : t.toFunctor ⋙ f.toFunctor = a.toFunctor ⋙ s.toFunctor :=
  InfinityCat.NerveCone.nerveMap_injective h.w

/-- The square commutes on points. -/
theorem obj_eq (w : W.obj) : s.obj (a.obj w) = f.obj (t.obj w) :=
  (Functor.congr_obj h.comp_eq w).symm

/-- Two points with the same image come from a point of the fibre product. -/
theorem exists_obj {x : X.obj} {p : P.obj} (hp : f.obj x = s.obj p) :
    ∃ w, t.obj w = x ∧ a.obj w = p := by
  obtain ⟨w, hw, hw'⟩ := InfinityCat.exists_simplex_of_isPullback (n := 0) h (nerveEquiv.symm x)
    (nerveEquiv.symm p) (nerveEquiv.injective hp)
  exact ⟨nerveEquiv w, congrArg nerveEquiv hw, congrArg nerveEquiv hw'⟩

/-- Two morphisms with the same image come from a morphism of the fibre product. -/
theorem exists_map {w w' : W.obj} (φ : t.obj w ⟶ t.obj w') (ψ : a.obj w ⟶ a.obj w')
    (hψ : s.map ψ = eqToHom (h.obj_eq w) ≫ f.map φ ≫ eqToHom (h.obj_eq w').symm) :
    ∃ g : w ⟶ w', t.map g = φ ∧ a.map g = ψ := by
  have hm {C : Type (u + 1)} [Category.{u} C] {x y x' y' : C} (e : x' = x) (e' : y' = y)
      {g : x ⟶ y} {g' : x' ⟶ y'} (h : g' = eqToHom e ≫ g ≫ eqToHom e'.symm) :
      ComposableArrows.mk₁ g = ComposableArrows.mk₁ g' := by
    subst e e'
    rw [h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨e, he, he'⟩ := InfinityCat.exists_edge_of_isPullback h (x := nerveEquiv.symm w)
    (y := nerveEquiv.symm w')
    (Edge.mk (ComposableArrows.mk₁ φ) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
    (Edge.mk (ComposableArrows.mk₁ ψ) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)) (by
      exact (nerveMap_app_mk₁ _ _).trans ((hm (h.obj_eq w) (h.obj_eq w') hψ).trans
        (nerveMap_app_mk₁ _ _).symm))
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  exact ⟨g, eq_of_mk₁_eq ((nerveMap_app_mk₁ _ _).symm.trans he),
    eq_of_mk₁_eq ((nerveMap_app_mk₁ _ _).symm.trans he')⟩

/-- Morphisms of a fibre product with the same components are equal. -/
theorem hom_ext {w w' : W.obj} {g g' : w ⟶ w'} (ht : t.map g = t.map g')
    (ha : a.map g = a.map g') : g = g' :=
  eq_of_mk₁_eq (InfinityCat.simplex_ext_of_isPullback (n := 1) h
    ((nerveMap_app_mk₁ _ _).trans ((congrArg _ ht).trans (nerveMap_app_mk₁ _ _).symm))
    ((nerveMap_app_mk₁ _ _).trans ((congrArg _ ha).trans (nerveMap_app_mk₁ _ _).symm)))

/-- The square commutes on morphisms of points. -/
theorem map_eq {w w' : W.obj} (g : w ⟶ w') : s.map (a.map g) =
    eqToHom (h.obj_eq w) ≫ f.map (t.map g) ≫ eqToHom (h.obj_eq w').symm := by
  exact Functor.congr_hom h.comp_eq.symm g

/-- The points over those that come from the other factor. -/
theorem range_obj : Set.range t.obj = f.obj ⁻¹' Set.range s.obj := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨a.obj w, h.obj_eq w⟩
  · rintro x ⟨p, hp⟩
    obtain ⟨w, hw, -⟩ := h.exists_obj hp.symm
    exact ⟨w, hw⟩

/-- A base change of a fully faithful morphism is fully faithful. -/
theorem bijective_map (hs : ∀ p p' : P.obj, Function.Bijective (s.map : (p ⟶ p') → _))
    (w w' : W.obj) : Function.Bijective (t.map : (w ⟶ w') → _) := by
  refine ⟨fun g g' hg => h.hom_ext hg ((hs _ _).1 ?_), fun φ => ?_⟩
  · rw [h.map_eq, h.map_eq, hg]
  · obtain ⟨ψ, hψ⟩ := (hs (a.obj w) (a.obj w')).2
      (eqToHom (h.obj_eq w) ≫ f.map φ ≫ eqToHom (h.obj_eq w').symm)
    obtain ⟨g, hg, -⟩ := h.exists_map φ ψ hψ
    exact ⟨g, hg⟩

end IsCartesian

end SatakeTheory.Transforms
