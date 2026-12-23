import Canon.Lemmas.TensorCat.CStar.Defs
import Canon.Lemmas.TensorCat.FusionTower.Dagger
import Canon.Lemmas.TensorCat.FusionTower.Level
import Mathlib.Algebra.Star.StarAlgHom

/-!
# The levels of the tower as star-algebras

For an object `A` of a unitary fusion category `C` and an object `z`, the endomorphisms of
`W_n ⊗ z` form a finite-dimensional star-algebra, and the class of a morphism of level `n` is a
unital star-homomorphism to the endomorphisms of `z` in the limit category. The ranges of these
homomorphisms exhaust the endomorphisms of `z` in the limit category
(`TensorCat.TowerLimit.exists_levelHom`).

## Main definitions

* `TensorCat.TowerLimit.levelHom A z n`: the level `n` of the endomorphisms of `z` in the limit
  category, as a star-homomorphism.

The star of the endomorphisms of an object is the dagger
(`TensorCat.DaggerCategory.starRingEnd`, a local instance here).
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Level

variable {A : C}

/-- The endomorphisms of `W_n ⊗ z` are finite-dimensional. -/
instance towerEnd_finiteDimensional [IsFusion ℂ C] (z : C) (n : ℕ) :
    FiniteDimensional ℂ (End (towerObj A n ⊗ z)) :=
  IsLocallyFinite.finite_hom (k := ℂ) (towerObj A n ⊗ z) (towerObj A n ⊗ z)

/-- The scalars of the endomorphisms of an object of the limit category are the classes of the
scalars of any level. -/
theorem TowerLimit.homMk_algebraMap (z : C) (n : ℕ) (r : ℂ) :
    TowerLimit.homMk (c := (⟨z⟩ : TowerLimit A)) (d := ⟨z⟩) n
        (algebraMap ℂ (End (towerObj A n ⊗ z)) r) =
      algebraMap ℂ (End (⟨z⟩ : TowerLimit A)) r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (TowerLimit.homMk_smul n r _).trans (congrArg (r • ·) (TowerLimit.homMk_id _ n))

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- The level `n` of the endomorphism algebra of an object of the limit category. -/
noncomputable def TowerLimit.levelHom (A : C) (z : C) (n : ℕ) :
    End (towerObj A n ⊗ z) →⋆ₐ[ℂ] End (⟨z⟩ : TowerLimit A) where
  toFun x := TowerLimit.homMk (c := ⟨z⟩) (d := ⟨z⟩) n x
  map_one' := TowerLimit.homMk_id _ n
  map_mul' x y := (TowerLimit.homMk_comp_homMk (c := (⟨z⟩ : TowerLimit A)) (d := ⟨z⟩) (e := ⟨z⟩)
    n y x).symm
  map_zero' := TowerLimit.homMk_zero n
  map_add' x y := TowerLimit.homMk_add n x y
  commutes' r := TowerLimit.homMk_algebraMap z n r
  map_star' x := (TowerLimit.dagger_homMk (c := (⟨z⟩ : TowerLimit A)) (d := ⟨z⟩) n x).symm

/-- The homomorphism of level `n` sends an endomorphism to its class. -/
theorem TowerLimit.levelHom_apply (z : C) (n : ℕ) (x : towerObj A n ⊗ z ⟶ towerObj A n ⊗ z) :
    TowerLimit.levelHom A z n x = TowerLimit.homMk (c := ⟨z⟩) (d := ⟨z⟩) n x :=
  rfl

/-- Every endomorphism of `z` in the limit category is the class of an endomorphism of some level.
-/
theorem TowerLimit.exists_levelHom (z : C) (y : End (⟨z⟩ : TowerLimit A)) :
    ∃ n x, TowerLimit.levelHom A z n x = y := by
  obtain ⟨n, x, rfl⟩ := TowerLimit.exists_homMk (c := (⟨z⟩ : TowerLimit A)) (d := ⟨z⟩) y
  exact ⟨n, x, rfl⟩

end Level

end TensorCat
