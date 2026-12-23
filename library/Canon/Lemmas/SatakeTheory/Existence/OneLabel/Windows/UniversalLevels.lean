import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Arrows that keep maps apart are universal

Let a functor to a category over operators be full over the identity, and let some arrow from an
object to a value of the functor be universal.  Then an arrow from this object to this value over
the same operator is universal too, as soon as it keeps the endomorphisms of the value apart.

## Main results

* `SatakeTheory.isStronglyCocartesian_of_injective`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor

namespace SatakeTheory

variable (k : Type*) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒮 : Type u₃} [Category.{v₃} 𝒮] {P : 𝒳 ⥤ 𝒮} {F : C ⥤ 𝒳}

/-- An endomorphism that loses no endomorphisms is an isomorphism. -/
theorem isIso_of_comp_ne_zero {Z : C} [FiniteDimensional k (Z ⟶ Z)] {e : Z ⟶ Z}
    (h : ∀ g : Z ⟶ Z, e ≫ g = 0 → g = 0) : IsIso e := by
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective (f := Linear.leftComp k Z e)
    ((injective_iff_map_eq_zero _).2 h) (𝟙 Z)
  refine ⟨g, hg, sub_eq_zero.1 (h _ ?_)⟩
  rw [Preadditive.comp_sub, ← Category.assoc, show e ≫ g = 𝟙 Z from hg, Category.id_comp,
    Category.comp_id, sub_self]

include k in
/-- **An arrow that keeps the endomorphisms apart is universal** if some arrow is. -/
theorem isStronglyCocartesian_of_injective {R S : 𝒮} {f : R ⟶ S} {x : 𝒳} {Z : C}
    [FiniteDimensional k (Z ⟶ Z)] (hF : ∀ g : F.obj Z ⟶ F.obj Z, P.IsHomLift (𝟙 S) g →
      ∃ e, F.map e = g) {η μ : x ⟶ F.obj Z} (hη : P.IsStronglyCocartesian f η)
    (hμ : P.IsHomLift f μ) (h : ∀ e : Z ⟶ Z, μ ≫ F.map e = μ ≫ F.map 0 → e = 0) :
    P.IsStronglyCocartesian f μ := by
  obtain rfl := IsHomLift.codomain_eq P f μ
  have : P.IsHomLift (f ≫ 𝟙 _) μ := by rwa [Category.comp_id]
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ := hη.universal_property' (𝟙 _) μ
  obtain ⟨e, rfl⟩ := hF g hg
  have : IsIso e := isIso_of_comp_ne_zero k fun g hg => h g (by
    rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, hg, Limits.comp_zero])
  have := IsStronglyCocartesian.of_isIso P (𝟙 (P.obj (F.obj Z))) (F.map e)
  rw [← Category.comp_id f]
  infer_instance

end SatakeTheory
