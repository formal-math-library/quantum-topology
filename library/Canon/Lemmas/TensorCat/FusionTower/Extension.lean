/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.FusionTower.Intertwiner
import Canon.Lemmas.TensorCat.FusionTower.Trace
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Extensions of the algebra of a tower by an algebra object

Let `B` be an object of a C*-fusion category `C`, with tower `W_n`, limit category `TowerLimit B`
and algebra `N₀ = End_𝔇(𝟙)`, and let `a` be an algebra object of `C` with a frame `F`. A
*pre-extension* of the tower by `a` is a star-algebra `R₀ ⊇ N₀` with finite-dimensional levels, a
faithful positive trace that restricts to the trace of `N₀`, and an `N₀`-bimodule map
`e : R₀ → N₀` that restricts to the identity, together with a family `q` indexed by the frame
which is a basis of `R₀` as a right `N₀`-module in the following sense: every `x` is
`∑ j, q j * coord j x` for right `N₀`-linear coordinates `coord j`, and the structure constants of
the left action of `N₀`, of the unit and of the multiplication in this basis are the sector of the
frame, the matrix of the unit of `a` and the matrix of the multiplication of `a`.

The module category supplies such a pre-extension, with `R₀` the union of the algebras
`End_M(W_n ⊙ X)`; the sector functor of the tower turns it into a `Subfactor.SectorPreModel`.

## Main definitions

* `TensorCat.TowerPreExtension B F`: a pre-extension of the tower of `B` by an algebra object with
  frame `F`.
-/

universe v' v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C]

/-- A pre-extension of the tower of `B` by an algebra object `a` with frame `F`: a star-algebra
`R₀` containing `N₀ = End_𝔇(𝟙)`, with levels, a faithful positive trace extending that of `N₀`,
generators that are partial isometries, an `N₀`-bimodule map `e` onto `N₀`, and a basis `q` of
`R₀` over `N₀` with coordinates `coord`, whose structure constants are the sector of `F` and the
matrices of the unit and the multiplication of `a`. -/
structure TowerPreExtension (B : C) {a : C} [MonObj a] (F : TowerFrame B a) where
  /-- The larger algebra. -/
  R₀ : Type v'
  [ringR : Ring R₀]
  [starRingR : StarRing R₀]
  [algebraR : Algebra ℂ R₀]
  [starModuleR : StarModule ℂ R₀]
  /-- The inclusion of `N₀`. -/
  ι : towerAlg B →⋆ₐ[ℂ] R₀
  ι_injective : Function.Injective ι
  /-- The levels of the larger algebra. -/
  Rl : ℕ → StarSubalgebra ℂ R₀
  Rl_mono : Monotone Rl
  Rl_exhaust : ∀ x, ∃ n, x ∈ Rl n
  Rl_finite : ∀ n, FiniteDimensional ℂ (Rl n)
  ι_mem : ∀ n, ∀ x ∈ towerLevel B n, ι x ∈ Rl n
  /-- The trace of the larger algebra. -/
  τ : R₀ →ₗ[ℂ] ℂ
  τ_ι : ∀ x : towerAlg B, τ (ι x) = TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit B) x
  τ_comm : ∀ x y, τ (x * y) = τ (y * x)
  τ_star : ∀ x, τ (star x) = starRingEnd ℂ (τ x)
  τ_nonneg : ∀ x, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0
  τ_faithful : ∀ x, τ (star x * x) = 0 → x = 0
  /-- Generators of the larger algebra that are partial isometries. -/
  gens : Set R₀
  adjoin_gens : Algebra.adjoin ℂ gens = ⊤
  gens_idem : ∀ x ∈ gens, star x * x * (star x * x) = star x * x
  /-- The bimodule map onto `N₀`. -/
  e : R₀ →ₗ[ℂ] towerAlg B
  e_ι : ∀ b, e (ι b) = b
  e_mul_ι : ∀ x b, e (x * ι b) = e x * b
  e_ι_mul : ∀ b x, e (ι b * x) = b * e x
  e_level : ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Rl n, e x ∈ towerLevel B n
  /-- The basis of the larger algebra as a right module over `N₀`. -/
  q : F.J → R₀
  /-- The coordinates in the basis. -/
  coord : F.J → R₀ →ₗ[ℂ] towerAlg B
  coord_mul_ι : ∀ j x b, coord j (x * ι b) = coord j x * b
  coord_q : ∀ j k, coord j (q k) = F.sector 1 j k
  coord_level : ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Rl n, ∀ j, coord j x ∈ towerLevel B n
  expand : ∀ x, ∑ j, q j * ι (coord j x) = x
  left : ∀ b k, ι b * q k = ∑ j, q j * ι (F.sector b j k)
  unit : ∑ j, q j * ι ((TowerFrame.unit B).intertwiner F (MonObj.one : 𝟙_ C ⟶ a) j ()) = 1
  mul : ∀ j k, q j * q k =
    ∑ l, q l * ι ((F.tensor F).intertwiner F (MonObj.mul : a ⊗ a ⟶ a) l (j, k))

end TensorCat
