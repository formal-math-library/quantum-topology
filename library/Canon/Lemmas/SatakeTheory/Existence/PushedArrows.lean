import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Cartesian arrows where objects can be pushed

When all objects of a category over another can be pushed along the morphisms of the base, a
cartesian arrow is strongly cartesian.  This is so when the nerve is a left fibration.

See more: Lurie, *Higher topos theory*, 2.4.4.

## Main results

* `SatakeTheory.isStronglyCartesian_of_isCartesian`
* `SatakeTheory.exists_isStronglyCocartesian_of_leftFibrations`
-/

universe u v

open CategoryTheory Functor SSet

namespace SatakeTheory

/-- **Cartesian arrows are strongly cartesian** where objects can be pushed. -/
theorem isStronglyCartesian_of_isCartesian {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] {p : 𝒳 ⥤ 𝒮}
    {R S : 𝒮} {f : R ⟶ S} {a b : 𝒳} {φ : a ⟶ b} [hφ : p.IsCartesian f φ]
    (h : ∀ (c : 𝒳) (w : p.obj c ⟶ R), ∃ (d : 𝒳) (ψ : c ⟶ d), p.IsStronglyCocartesian w ψ) :
    p.IsStronglyCartesian f φ where
  universal_property' {c} w g hg := by
    obtain ⟨d, ψ, hψ⟩ := h c w
    let g' := IsStronglyCocartesian.map p w ψ (g := f) rfl g
    have hg' : p.IsHomLift f g' := IsStronglyCocartesian.map_isHomLift p w ψ rfl g
    have hψg : ψ ≫ g' = g := IsStronglyCocartesian.fac p w ψ rfl g
    obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := hφ.universal_property g'
    refine ⟨ψ ≫ χ, ⟨?_, by rw [Category.assoc, hχ', hψg]⟩, fun χ₁ ⟨h₁, h₁'⟩ => ?_⟩
    · exact Category.comp_id w ▸ IsHomLift.comp p w (𝟙 R) ψ χ
    let χ₂ := IsStronglyCocartesian.map p w ψ (g := 𝟙 R) (Category.comp_id w).symm χ₁
    have h₂ : p.IsHomLift (𝟙 R) χ₂ :=
      IsStronglyCocartesian.map_isHomLift p w ψ (Category.comp_id w).symm χ₁
    have h₂' : ψ ≫ χ₂ = χ₁ := IsStronglyCocartesian.fac p w ψ (Category.comp_id w).symm χ₁
    rw [← h₂', hu χ₂ ⟨h₂, ?_⟩]
    exact IsStronglyCocartesian.ext p w ψ f (by rw [← Category.assoc, h₂', h₁', hψg])

/-- **Objects can be pushed** when the nerve is a left fibration. -/
theorem exists_isStronglyCocartesian_of_leftFibrations {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] {q : C ⥤ D} (hq : leftFibrations (nerveMap q)) (a : C) {d : D}
    (f : q.obj a ⟶ d) : ∃ (b : C) (φ : a ⟶ b), q.IsStronglyCocartesian f φ := by
  obtain ⟨b, φ, hφ⟩ := LanglandsTheory.exists_isHomLift_of_leftFibrations hq a f
  obtain rfl : q.obj b = d := IsHomLift.codomain_eq q f φ
  obtain rfl : f = q.map φ := IsHomLift.eq_of_isHomLift q f φ
  refine ⟨b, φ, ⟨fun {c} w g hg => ?_⟩⟩
  obtain ⟨χ, ⟨rfl, hχ⟩, hu⟩ := LanglandsTheory.existsUnique_factor_of_leftFibrations hq φ g w
    (IsHomLift.eq_of_isHomLift q _ g)
  exact ⟨χ, ⟨inferInstance, hχ⟩, fun χ' ⟨h, h'⟩ =>
    hu χ' ⟨(IsHomLift.eq_of_isHomLift q _ χ').symm, h'⟩⟩

end SatakeTheory
