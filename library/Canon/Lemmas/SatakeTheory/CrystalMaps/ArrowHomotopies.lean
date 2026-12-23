import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Functors that agree at the ends of a homotopy

Let `H` and `R` be functors `V ⥤ Z` with common retractions at two ends, `R` full.  On arrows
between objects where `H` and `R` agree the two restrictions of `H` agree.  The functors commute
strictly, as pullbacks of sheaves do, so arrows are compared in the arrow category.

## Main results

* `SatakeTheory.arrowMk_map_eq_of_homotopy`.
-/

open CategoryTheory

namespace SatakeTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- An arrow between values of a full functor is a value. -/
theorem exists_arrowMk_map_eq (G : C ⥤ D) {X Y : C}
    (hG : Function.Surjective (G.map : (X ⟶ Y) → _)) {X' Y' : D} (hX : X' = G.obj X)
    (hY : Y' = G.obj Y) (f : X' ⟶ Y') : ∃ g : X ⟶ Y, Arrow.mk (G.map g) = Arrow.mk f := by
  subst hX hY
  obtain ⟨g, rfl⟩ := hG f
  exact ⟨g, rfl⟩

/-- Equal arrows have equal images. -/
theorem arrowMk_map_congr (F : C ⥤ D) {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (F.map f) = Arrow.mk (F.map g) :=
  congrArg F.mapArrow.obj h

/-- Equal functors have equal values. -/
theorem arrowMk_map_of_eq {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) :
    Arrow.mk (F.map f) = Arrow.mk (G.map f) := by
  rw [h]

/-- **The two ends of a homotopy agree** on arrows between objects where it is constant. -/
theorem arrowMk_map_eq_of_homotopy {R H : C ⥤ D} [R.Full] {I₀ I₁ : D ⥤ C} (hR₀ : R ⋙ I₀ = 𝟭 C)
    (hR₁ : R ⋙ I₁ = 𝟭 C) (h₁ : H ⋙ I₁ = 𝟭 C) {X Y : C} (hX : H.obj X = R.obj X)
    (hY : H.obj Y = R.obj Y) (f : X ⟶ Y) : Arrow.mk ((H ⋙ I₀).map f) = Arrow.mk f := by
  obtain ⟨g, hg⟩ := exists_arrowMk_map_eq R R.map_surjective hX hY (H.map f)
  have h : Arrow.mk g = Arrow.mk f := (arrowMk_map_of_eq hR₁ g).symm.trans
    ((arrowMk_map_congr I₁ hg).trans (arrowMk_map_of_eq h₁ f))
  exact ((arrowMk_map_congr I₀ hg).symm.trans (arrowMk_map_of_eq hR₀ g)).trans h

end SatakeTheory
