import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Symmetric monoidal higher categories as bundled objects

A symmetric monoidal `(∞, n)`-category is a symmetric monoidal complete `n`-fold Segal space.
Structures which need strict spaces of morphisms to be homotopy fibres ask injective fibrancy of
the diagram as a field of their own.
-/

universe u

namespace Canon

/-- A symmetric monoidal `(∞, n)`-category: a symmetric monoidal complete `n`-fold Segal space.

-/
structure SymmetricMonoidalInfinityNCategory (n : ℕ) where
  /-- The diagram. -/
  space : GammaSpace.{u} n
  /-- It is a symmetric monoidal complete `n`-fold Segal space. -/
  symmetricMonoidal : space.IsSymmetricMonoidalCompleteNFoldSegalSpace

end Canon
