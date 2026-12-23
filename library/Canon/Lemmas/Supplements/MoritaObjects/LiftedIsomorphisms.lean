import Mathlib.CategoryTheory.Iso

/-!
# Isomorphisms lift along functors that lift factorizations

Let `F` be a functor such that each factorization of `F f` into two morphisms through some `F R`
comes from one of `f`.  If the endomorphisms of `x` commute, then each isomorphism of `F x` with a
value `F y` comes from an isomorphism of `x` with `y`.
-/

open CategoryTheory

namespace Supplements

/-- **Isomorphisms lift along a functor that lifts factorizations**, if the endomorphisms of their
source commute. -/
theorem exists_iso_of_factorizations {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    (h : ∀ {P Q R : C} (f : P ⟶ Q) (a : F.obj P ⟶ F.obj R) (b : F.obj R ⟶ F.obj Q),
      a ≫ b = F.map f → ∃ (a' : P ⟶ R) (b' : R ⟶ Q), a' ≫ b' = f ∧ F.map a' = a ∧ F.map b' = b)
    {x : C} (hx : ∀ f g : x ⟶ x, f ≫ g = g ≫ f) {y : C} (i : F.obj x ≅ F.obj y) :
    ∃ j : x ≅ y, F.mapIso j = i := by
  obtain ⟨a, b, hab, -, -⟩ := h (𝟙 x) i.hom i.inv (by simp)
  obtain ⟨c, d, hcd, -, hd⟩ := h (𝟙 y) i.inv i.hom (by simp)
  have hr : d ≫ b ≫ a ≫ c = 𝟙 x := by
    simpa [reassoc_of% hcd, hab] using (hx (a ≫ c) (d ≫ b)).symm
  have hc : c = b ≫ a ≫ c := by simpa [reassoc_of% hcd] using (congrArg (c ≫ ·) hr).symm
  exact ⟨⟨d, c, (congrArg (d ≫ ·) hc).trans hr, hcd⟩, Iso.ext hd⟩

end Supplements
