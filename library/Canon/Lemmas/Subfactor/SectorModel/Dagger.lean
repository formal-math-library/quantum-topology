import Canon.Lemmas.Subfactor.SectorModel.Model
import Canon.TensorCat.Unitary

/-!
# The algebraic model of a subfactor and the dagger of the fusion category

Let `D` be a fusion category with a dagger and `S` the core of an algebraic model of a subfactor
for `D` (`Subfactor.SectorCore`), with its monoidal functor `Φ` from `D` to the sectors of the
algebra `N₀`. The functor `Φ` is compatible with the dagger when it is unitary in the sense of
matrices: the matrix of the dagger of a morphism is the conjugate transpose of its matrix, and
the matrices of the inverses of the tensorator and of the unit morphism of `Φ` are the conjugate
transposes of their matrices. This is the property that makes the functor from `D` to the
bimodules over the closure of `N₀` commute with adjoints.

## Main definitions

* `Subfactor.SectorCore.IsDagger S`: the functor to sectors of `S` is unitary in the sense of
  matrices.
-/

universe v₁ u₁ v v'

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

open TensorCat.DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The functor `Φ` to the sectors of `N₀` of the core of an algebraic model is compatible with a
dagger of the category `D`: the matrix of the dagger of a morphism is the conjugate transpose of
the matrix of the morphism, and the matrices of the inverse of the tensorator and of the inverse
of the unit morphism of `Φ` are the conjugate transposes of the matrices of the tensorator and
of the unit morphism. -/
structure SectorCore.IsDagger {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [TensorCat.DaggerCategory D] {dim : D → ℝ}
    (S : SectorCore.{v₁, u₁, v, v'} D dim) : Prop where
  /-- The matrix of the dagger of a morphism is the conjugate transpose of its matrix. -/
  map_dagger_mat : ∀ {c d : D} (g : c ⟶ d), (S.Φ.map (dagger g)).mat = ((S.Φ.map g).mat)ᴴ
  /-- The matrix of the inverse of the tensorator is the conjugate transpose of the matrix of
  the tensorator. -/
  δ_mat : ∀ c d : D, (δ S.Φ c d).mat = ((μ S.Φ c d).mat)ᴴ
  /-- The matrix of the inverse of the unit morphism is the conjugate transpose of the matrix
  of the unit morphism. -/
  η_mat : (η S.Φ).mat = ((ε S.Φ).mat)ᴴ

end Subfactor
