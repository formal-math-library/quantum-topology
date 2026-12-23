import Canon.Other.Proofs.HigherCategory.Manifold.Disk
import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal

/-!
# Symmetric monoidal functors on manifolds and disk algebras

For a symmetric monoidal quasicategory `V`, the `∞`-categories of symmetric monoidal functors into
`V` from manifolds and from disk unions, both with all their open embeddings, and the restriction
from the first to the second. A disk algebra is a functor of the second kind.
-/

open CategoryTheory Simplicial

namespace Canon

variable (n : ℕ) (V : SymmetricMonoidalQuasicategory.{1})

/-- The `∞`-category of `n`-disk algebras: symmetric monoidal functors from disk unions and all
their open embeddings, with neither framing nor orientation.

-/
noncomputable def UnframedDiskAlgebra : SSet.{1} :=
  RelativeNerve.functorSpace (diskDiagram n) V.diagram

/-- The `∞`-category of symmetric monoidal functors from manifolds and their open embeddings, the
manifolds being the finitary ones.


-/
noncomputable abbrev ManifoldFunctor : SSet.{1} :=
  RelativeNerve.functorSpace (manifoldDiagram n) V.diagram

/-- Evaluation on disks: the restriction of symmetric monoidal functors on manifolds to disk
unions. On homology theories it is the evaluation on `ℝⁿ` of the classification theorem.

-/
noncomputable def evalDisks : ManifoldFunctor n V ⟶ UnframedDiskAlgebra n V :=
  RelativeNerve.precomp (diskIncl n)

end Canon
