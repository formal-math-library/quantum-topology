/-
The objects of the dual category are all right exact module endofunctors.
-/
import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.Checks.ModuleEquivalence

/-!
# The right exact module endofunctors are the objects of the dual category

An object of the dual category `TensorCat.ModuleEnd k C M` is a right exact module endofunctor of
`M` that is moreover additive and `k`-linear. On a linear module category with finite direct sums
the last two conditions follow from the others.

## Main results

* `TensorCat.existsUnique_moduleEnd_eq`: every right exact module endofunctor is the functor of
  exactly one object of the dual category.
-/

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

universe w v₁ u₁ v₂ u₂

/-- Let `M` be a linear module category with finite direct sums over `C`. Every right exact functor
`F : M ⥤ M` with a module structure `h` underlies exactly one object of the dual category
`ModuleEnd k C M`: such a functor is additive and `k`-linear. -/
theorem existsUnique_moduleEnd_eq (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [HasFiniteBiproducts M] (F : M ⥤ M) [PreservesFiniteColimits F] (h : F.LeftLinear C) :
    ∃! G : ModuleEnd k C M,
      (⟨G.toFunctor, G.leftLinear⟩ : Σ F : M ⥤ M, F.LeftLinear C) = ⟨F, h⟩ := by
  have := hasBinaryBiproducts_of_finite_biproducts M
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have ha : F.Additive := F.additive_of_preservesBinaryBiproducts
  refine ⟨⟨F, ha, Checks.linear_of_leftLinear k C F, inferInstance, h⟩, rfl, ?_⟩
  rintro ⟨G, _, _, _, g⟩ e
  cases e
  rfl

end TensorCat
