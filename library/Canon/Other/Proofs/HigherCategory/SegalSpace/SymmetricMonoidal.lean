import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Symmetric monoidal n-fold Segal spaces

A symmetric monoidal structure is a diagram over Segal's category of finite pointed sets whose
Segal maps to the powers of the level at one point are levelwise weak equivalences.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace Canon

namespace GammaSpace

variable {n : ℕ}

/-- The Segal map, at one multi-index, from level `⟨m⟩` to the `m`-th power of level `⟨1⟩`. -/
noncomputable def segalMap (A : GammaSpace.{u} n) (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    (A.level m).obj k ⟶ ∏ᶜ fun _ : Fin m ↦ (A.level 1).obj k :=
  Pi.lift fun β ↦ (A.levelMap (SegalGamma.proj m β)).app k

/-- A symmetric monoidal `n`-fold Segal space: each level is an `n`-fold Segal space and every
Segal map is a levelwise weak equivalence.



-/
structure IsSymmetricMonoidalNFoldSegalSpace (A : GammaSpace.{u} n) : Prop where
  /-- Every level is an `n`-fold Segal space. -/
  isNFold : ∀ m, (A.level m).IsNFoldSegalSpace
  /-- The Segal maps are levelwise weak equivalences, including for `m = 0`. -/
  segal : ∀ m k, IsWeakEquivalence (A.segalMap m k)

/-- A symmetric monoidal complete `n`-fold Segal space, that is a symmetric monoidal
`(∞, n)`-category.

-/
structure IsSymmetricMonoidalCompleteNFoldSegalSpace (A : GammaSpace.{u} n) : Prop
    extends IsSymmetricMonoidalNFoldSegalSpace A where
  /-- Every level is complete. -/
  isComplete : ∀ m, (A.level m).IsCompleteNFoldSegalSpace

end GammaSpace

end Canon
