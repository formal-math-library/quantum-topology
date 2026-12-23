import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints

/-!
# Prestacks of points with a choice

Let a family of points of a prestack in groupoids contain the targets of all morphisms from its
members.  Then its members, with the morphisms of points, form a prestack in groupoids.  So one may
add data to the points that morphisms need not respect.

## Main definitions

* `SatakeTheory.chosenPoints`: the prestack, with `SatakeTheory.chosenPointsι`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k] (Y : ClassicalPrestack k) {T : Type (u + 1)} (f : T → Y.obj)
  (hf : ∀ {t : T} {y : Y.obj}, (f t ⟶ y) → y ∈ Set.range f)

include hf in
/-- The members of a family of points. -/
def chosenPoints : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (inducedFunctor f ⋙ Y.p)
  exists_lift (a : InducedCategory Y.obj f) S g := by
    obtain ⟨b, φ, hφ⟩ := Y.exists_lift (f a) g
    obtain ⟨b, rfl⟩ := hf φ
    exact ⟨b, InducedCategory.homMk φ,
      IsHomLift.of_fac' (inducedFunctor f ⋙ Y.p) g _ rfl
        (@IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ _ φ hφ)
        (@IsHomLift.fac' _ _ _ _ Y.p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique (inducedFunctor f ⋙ Y.p) φ fun g φ' h => by
      have := Y.isStronglyCocartesian φ.hom
      have : Y.p.IsHomLift (Y.p.map φ.hom ≫ g) φ'.hom :=
        (show Y.p.map φ'.hom = Y.p.map φ.hom ≫ g from h) ▸ IsHomLift.map Y.p φ'.hom
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
        Functor.IsStronglyCocartesian.universal_property Y.p (Y.p.map φ.hom) φ.hom g _ rfl φ'.hom
      refine ⟨InducedCategory.homMk χ, ⟨(IsHomLift.eq_of_isHomLift Y.p g χ).symm,
        InducedCategory.hom_ext hc⟩,
        fun χ' hχ' => InducedCategory.hom_ext (hu χ'.hom ⟨?_, congrArg (·.hom) hχ'.2⟩)⟩
      exact (show Y.p.map χ'.hom = g from hχ'.1) ▸ IsHomLift.map Y.p χ'.hom

/-- The points without the choice. -/
def chosenPointsι : (chosenPoints Y f hf).toBasedCategory ⥤ᵇ Y.toBasedCategory where
  toFunctor := inducedFunctor f
  w := rfl

end SatakeTheory
