import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.CStarPositive
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Unitary isomorphisms in categories with a C*-positive dagger

In a locally finite `ℂ`-linear category with a C*-positive dagger, isomorphic objects are
unitarily isomorphic. For an isomorphism `e : X ≅ Y` write `e† ∘ e = g† ∘ g` with `g` an
endomorphism of `X`; then `g` has a one-sided inverse, so it is invertible because the
endomorphisms of `X` are finite-dimensional, and `e ∘ g⁻¹` is unitary. This is the polar
decomposition without square roots.

## Main results

* `TensorCat.comp_eq_id_of_comp_eq_id`: a one-sided inverse of an endomorphism is two-sided.
* `TensorCat.exists_unitary_iso_of_isCStarPositive`: isomorphic objects are unitarily isomorphic.
-/

universe v u

namespace TensorCat

open CategoryTheory DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- In a `ℂ`-linear category with finite-dimensional morphism spaces, an endomorphism `g` with
`g ≫ h = 𝟙` also satisfies `h ≫ g = 𝟙`. -/
theorem comp_eq_id_of_comp_eq_id {X : C} [FiniteDimensional ℂ (X ⟶ X)] {g h : X ⟶ X}
    (hgh : g ≫ h = 𝟙 X) : h ≫ g = 𝟙 X := by
  have hinj : Function.Injective (Linear.rightComp ℂ X g : (X ⟶ X) →ₗ[ℂ] (X ⟶ X)) := by
    intro x y hxy
    have h1 : (x ≫ g) ≫ h = (y ≫ g) ≫ h := congrArg (· ≫ h) hxy
    rwa [Category.assoc, Category.assoc, hgh, Category.comp_id, Category.comp_id] at h1
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj (𝟙 X)
  have hx' : x ≫ g = 𝟙 X := hx
  have hxh : x = h := by
    calc x = x ≫ g ≫ h := by rw [hgh, Category.comp_id]
      _ = h := by rw [← Category.assoc, hx', Category.id_comp]
  rw [← hxh, hx']

variable [DaggerCategory C]

/-- **Polar decomposition of an isomorphism.** In a locally finite `ℂ`-linear category with a
C*-positive dagger, isomorphic objects are unitarily isomorphic. -/
theorem exists_unitary_iso_of_isCStarPositive [IsLocallyFinite ℂ C] (hC : IsCStarPositive C)
    {X Y : C} (e : X ≅ Y) : ∃ u : X ≅ Y, dagger u.hom = u.inv := by
  have : FiniteDimensional ℂ (X ⟶ X) := IsLocallyFinite.finite_hom (k := ℂ) X X
  obtain ⟨g, hg⟩ := hC e.hom
  have h1 : g ≫ (dagger g ≫ dagger e.inv ≫ e.inv) = 𝟙 X := by
    rw [← Category.assoc, ← hg, Category.assoc, ← Category.assoc (dagger e.hom),
      dagger_hom_comp_dagger_inv, Category.id_comp, e.hom_inv_id]
  have h2 : (dagger g ≫ dagger e.inv ≫ e.inv) ≫ g = 𝟙 X := comp_eq_id_of_comp_eq_id h1
  let γ : X ≅ X := ⟨g, dagger g ≫ dagger e.inv ≫ e.inv, h1, h2⟩
  have h3 : dagger γ.inv ≫ dagger g = 𝟙 X := dagger_inv_comp_dagger_hom γ
  have h4 : dagger g ≫ dagger γ.inv = 𝟙 X := dagger_hom_comp_dagger_inv γ
  refine ⟨γ.symm ≪≫ e, ?_⟩
  change dagger (γ.inv ≫ e.hom) = e.inv ≫ g
  rw [dagger_comp]
  calc dagger e.hom ≫ dagger γ.inv
      = e.inv ≫ (e.hom ≫ dagger e.hom) ≫ dagger γ.inv := by
        rw [Category.assoc, e.inv_hom_id_assoc]
    _ = e.inv ≫ g := by rw [hg, Category.assoc, h4, Category.comp_id]

end TensorCat
