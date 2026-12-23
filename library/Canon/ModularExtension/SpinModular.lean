import Canon.ModularExtension.SuperModularFermion
import Canon.TensorCat.Modular
import Canon.TensorCat.Unitary

/-!
# Spin modular categories

A spin modular category is a unitary modular category with a chosen fermion: an invertible
object `f` with `f ⊗ f ≅ 𝟙` whose twist is `-1`.  The unit object and `f` then span a copy of
the category of super vector spaces, and every simple object braids with `f` by a sign.

## Main definition

* `TensorCat.IsSpinModular B θ f`: the unitary modular category `B`, with its twist `θ`, and
  the object `f` form a spin modular category.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A spin modular category is a pair of a unitary modular category `B` and a fermion `f` of
`B`: an invertible object with `f ⊗ f ≅ 𝟙` whose twist is `-1`.  Here `B` is a unitary braided
fusion category with trivial Müger centre, its twist is the ribbon structure `θ` that gives
every simple object a positive dimension, `f` is a fermion for `θ` in the sense of
`TensorCat.IsFermion`, invertible with `θ_f = -1`, and the tensor square of `f` is isomorphic
to the unit object.

Convention: the twist of the unitary modular category is the ribbon structure `θ`, an argument, asked to give every simple object a positive dimension: there is at most one such ribbon structure, that of the unitary structure.

See more: rowell-wang-math-tqc p.42
See more: rowell-wang-math-tqc p.42 -/
def IsSpinModular (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B]
    [DaggerCategory B] (θ : 𝟭 B ≅ 𝟭 B) (f : B) : Prop :=
  IsUnitaryModular B ∧ IsPremodular ℂ θ ∧
    (∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) ∧
    IsFermion θ f ∧ Nonempty (f ⊗ f ≅ 𝟙_ B)

end TensorCat
