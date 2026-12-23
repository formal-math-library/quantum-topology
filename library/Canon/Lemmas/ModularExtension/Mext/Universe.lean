import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.TensorCat.UnitaryModel
import Canon.ModularExtension.Basic

/-!
# Minimal extensions in any universes give modular extensions

A modular extension of `B` (`TensorCat.ModularExtension B`) has its carrier in the universes
of `B`.  A minimal extension `ι : B ⥤ M` of `B` by a unitary modular category `M` whose
objects and morphisms lie in any universes is nevertheless equivalent, as an extension, to a
modular extension of `B`: `M` has a model in the universes of `B`
(`TensorCat.exists_unitaryModular_model`), and `ι` followed by an inverse of the equivalence
is a minimal extension.

## Main results

* `TensorCat.IsMinimalExtension.exists_unitaryModular_model`: a minimal extension by a unitary
  modular category has a model in any universes.
* `TensorCat.ModularExtension.exists_of_isMinimalExtension`: the modular extension.
-/

universe v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

section Model

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M] [DaggerCategory M] [IsUnitaryModular M]

/-- A minimal extension `ι : B ⥤ M` of `B` by a unitary modular category `M` has, for any
universes `u` and `v`, a model with objects in `Type u` and morphisms in `Type v`: a minimal
extension `ι' : B ⥤ C` of `B` by a unitary modular category `C` that is equivalent to `ι` as an
extension of `B`. -/
theorem IsMinimalExtension.exists_unitaryModular_model {ι : B ⥤ M} [ι.Braided]
    (h : IsMinimalExtension ι) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : IsFusion ℂ C)
      (_ : DaggerCategory C) (_ : IsUnitaryModular C) (ι' : B ⥤ C) (_ : ι'.Braided),
      IsMinimalExtension ι' ∧ IsEquivalentExtension ι' ι := by
  obtain ⟨C, _, _, _, _, _, hC, _, hUM, G, hG, hEq, hAdd, hLin, -⟩ :=
    TensorCat.exists_unitaryModular_model.{v, v₂, u, u₂} M
  let a : C ≌ M := G.asEquivalence
  let _ : a.functor.Braided := hG
  let _ : a.inverse.Braided := inverseBraided a
  have : a.functor.Additive := hAdd
  have : a.functor.Linear ℂ := hLin
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hC,
    inferInstance, hUM, ι ⋙ a.inverse, inferInstance, h.comp_equivalence a.inverse,
    (IsEquivalentExtension.comp_equivalence ι a.inverse).symm⟩

end Model

namespace ModularExtension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M] [DaggerCategory M] [IsUnitaryModular M]

/-- A minimal extension `ι : B ⥤ M` of `B` by a unitary modular category `M`, in any
universes, is equivalent as an extension of `B` to a modular extension of `B`. -/
theorem exists_of_isMinimalExtension (ι : B ⥤ M) [ι.Braided] (h : IsMinimalExtension ι) :
    ∃ E : ModularExtension B, IsEquivalentExtension E.ι ι := by
  obtain ⟨C, _, _, _, _, _, _, _, _, ι', _, hmin, heq⟩ :=
    h.exists_unitaryModular_model.{v, v, v₂, u, u, u₂}
  exact ⟨{ carrier := C, ι := ι', isMinimalExtension := hmin }, heq⟩

end ModularExtension

end TensorCat
