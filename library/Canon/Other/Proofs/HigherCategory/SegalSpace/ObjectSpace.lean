import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# The space of objects of a symmetric monoidal Segal space

The space in bidegree `(⟨1⟩, [0], …, [0])` of a `Γ`-object in `n`-uple simplicial spaces. For a
complete symmetric monoidal `n`-fold Segal space it is the underlying `∞`-groupoid.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

/-- The space of objects `A⟨1⟩_{0, …, 0}`; for a symmetric monoidal complete `n`-fold Segal space it
is the underlying `∞`-groupoid.


-/
abbrev GammaSpace.objectSpace {n : ℕ} (A : GammaSpace n) : SSet.{u} :=
  A.obj (SegalGamma.mk 1, op (MultiSimplex.zero n))

end Canon
