/-
The endomorphisms of the unit object through a fully faithful linear monoidal functor.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Endomorphisms of the unit object and fully faithful monoidal functors

A fully faithful linear monoidal functor `F : C ⥤ D` identifies the endomorphisms of the unit
object of `D` with those of the unit object of `C`, through the unit isomorphism of `F`. So if
the endomorphisms of the unit object of `C` are the scalars, so are those of `D`.

## Main result

* `TensorCat.bijective_algebraMap_end_unit_of_fullyFaithful`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- If `F : C ⥤ D` is a fully faithful linear monoidal functor and the endomorphisms of the
unit object of `C` are the scalars, then the endomorphisms of the unit object of `D` are the
scalars: an endomorphism `f` of `𝟙_ D` is the conjugate by the unit isomorphism of `F` of the
image of an endomorphism of `𝟙_ C`. -/
theorem bijective_algebraMap_end_unit_of_fullyFaithful (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ D))) := by
  have key : ∀ a : k, algebraMap k (End (𝟙_ D)) a =
      ε F ≫ F.map (algebraMap k (End (𝟙_ C)) a) ≫ η F := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    show a • 𝟙 (𝟙_ D) = ε F ≫ F.map (a • 𝟙 (𝟙_ C)) ≫ η F
    rw [F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ε_η]
  constructor
  · intro a b hab
    rw [key, key] at hab
    have h1 : F.map (algebraMap k (End (𝟙_ C)) a) = F.map (algebraMap k (End (𝟙_ C)) b) := by
      have := congrArg (fun f => η F ≫ f ≫ ε F) hab
      simpa using this
    exact h.1 (F.map_injective h1)
  · intro f
    obtain ⟨a, ha⟩ := h.2 (F.preimage (η F ≫ f ≫ ε F))
    refine ⟨a, ?_⟩
    rw [key, ha, F.map_preimage]
    simp

end TensorCat
