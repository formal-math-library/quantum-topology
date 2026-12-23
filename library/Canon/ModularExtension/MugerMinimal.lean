import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.Unitary

/-!
# Minimal modular extensions of a unitary pre-modular category

A unitary pre-modular category `C` may have transparent objects; they form its Müger centre
`Z₂(C)`.  A unitary modular category that contains `C` has at least the dimension
`dim C · dim Z₂(C)`, and a minimal modular extension of `C` is one in which this bound is
attained.

## Main definition

* `TensorCat.IsUnitaryMinimalModularExtension ι`: the braided functor `ι : C ⥤ M` from a
  unitary pre-modular category is a minimal modular extension of `C`.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided monoidal functor `ι : C ⥤ M` from a unitary pre-modular category `C` to a
braided fusion category `M` with a dagger is a minimal modular extension of `C` when `M` is a
unitary modular category, `ι` is a `ℂ`-linear, full and faithful functor, and
`dim M = dim C · dim Z₂(C)`: the global dimension of `M` is the product of the global
dimensions of `C` and of the Müger centre `Z₂(C)` of `C`, the full subcategory of the objects
of `C` whose double braiding with every object of `C` is the identity.

Convention: a unitary pre-modular category is a unitary braided fusion category, its twist being the one fixed by the unitary structure and not an argument; `dim` is the global dimension `TensorCat.globalDim`, in a unitary fusion category the sum of the squared dimensions of the simple objects.

See more: muger-structure-modular-categories p.15
See more: lan-kong-wen-modular-extensions p.15
See more: muger-structure-modular-categories p.15 -/
structure IsUnitaryMinimalModularExtension {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [RightRigidCategory M] [IsFusion ℂ M] [DaggerCategory M] (ι : C ⥤ M) [ι.Braided] :
    Prop where
  isUnitaryModular : IsUnitaryModular M
  additive : ι.Additive
  linear : ι.Linear ℂ
  full : ι.Full
  faithful : ι.Faithful
  globalDim_eq :
    globalDim ℂ M = globalDim ℂ C * globalDim ℂ (mugerCenter C).FullSubcategory

end TensorCat
