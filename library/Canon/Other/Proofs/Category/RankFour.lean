import Canon.Other.Proofs.Category.Modular.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Ising and three-fermion categories

The fusion categories that occur as minimal modular extensions of super vector spaces: Ising
categories, which are not pointed, and among the pointed ones the three-fermion category.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

/-- An Ising category: a fusion category over `ℂ` whose simple objects are, up to isomorphism,
exactly the unit and two others `δ` and `X`, with `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X ≅ X ⊗ δ` and
`X ⊗ X ≅ 𝟙 ⊕ δ`. By Proposition B.3 of the source these are exactly the fusion categories of
Frobenius-Perron dimension `4` that are not pointed.


-/
def IsIsingCategory (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] : Prop :=
  IsFusionCategory ℂ C ∧
    ∃ δ X : C, Simple δ ∧ Simple X ∧ ¬ Nonempty (δ ≅ 𝟙_ C) ∧ ¬ Nonempty (X ≅ 𝟙_ C) ∧
      ¬ Nonempty (X ≅ δ) ∧
      (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ X)) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ X ≅ X) ∧ Nonempty (X ⊗ δ ≅ X) ∧
      Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ δ)

/-- The three-fermion category: a ribbon fusion category over `ℂ` with four classes of simple
objects, each simple object squaring to the unit and of dimension one, and each simple object
other than the unit a fermion, with twist `-1`. Their classes then form the group `ℤ/2 × ℤ/2`.


-/
structure IsThreeFermionCategory (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [BraidedCategory C] [RibbonCategory C] : Prop where
  /-- Simple objects other than the unit have twist `-1`. -/
  twist_eq : ∀ X : C, Simple X → ¬ Nonempty (X ≅ 𝟙_ C) → (RibbonCategory.twist X).hom = -𝟙 X
  /-- Simple objects have dimension one. -/
  catDim_eq : ∀ X : C, Simple X → catDim X = 𝟙 (𝟙_ C)
  /-- There are four classes of simple objects. -/
  rank_eq : simpleRank C = 4
  /-- Simple objects square to the unit. -/
  tensor_self : ∀ X : C, Simple X → Nonempty (X ⊗ X ≅ 𝟙_ C)
  /-- The category is fusion. -/
  isFusion : IsFusionCategory ℂ C

end Canon
