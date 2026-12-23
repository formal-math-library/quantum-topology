/-
Seeds of geometric type and their extended exchange matrices.
-/
import Canon.Cluster.SemifieldSeed
import Canon.Cluster.TropicalSemifield
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Seeds of geometric type

The coefficients of a cluster algebra of geometric type are Laurent monomials in finitely many
frozen variables: their semifield is the tropical semifield on the frozen variables.  The exchange
matrix of a seed and the exponents of its coefficients then make up one rectangular matrix, the
extended exchange matrix, with a column for every cluster variable and a row for every cluster
variable and every frozen variable.

## Main definition

* `Cluster.SemifieldSeed.IsGeometricType S u E`: the seed `S` is of geometric type with frozen
  variables `u` and extended exchange matrix `E`.
-/

namespace Cluster.SemifieldSeed

open ClusterAlgebra

variable {P F ι J : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype J]

/-- The seed `S = (x, y, B)` is **of geometric type**, with frozen variables `u` and **extended
exchange matrix** `E`: its coefficients lie in the tropical semifield on the finite family `u`, the
upper part of `E`, the rows of the cluster variables, is the exchange matrix `B`, and the lower
part, the rows of the frozen variables, encodes the coefficients, `y k` being the product of the
powers `u j ^ E j k`.

See more: msw-bases-cluster-algebras p.8
See more: msw-bases-cluster-algebras p.6
Convention: a property of a seed, the frozen variables and a matrix with rows labelled by the disjoint union of the labels of the cluster and of the frozen variables; the labels of the cluster may be of any type. -/
structure IsGeometricType (S : SemifieldSeed P F ι) (u : J → P) (E : Matrix (ι ⊕ J) ι ℤ) :
    Prop where
  /-- The coefficients lie in the tropical semifield on the frozen variables. -/
  isTropicalSemifield : IsTropicalSemifield u
  /-- The upper part of the extended exchange matrix is the exchange matrix. -/
  toRows₁_eq : E.toRows₁ = S.B
  /-- The lower part of the extended exchange matrix holds the exponents of the coefficients. -/
  y_eq : ∀ k, S.y k = ∏ j, u j ^ E.toRows₂ j k

end Cluster.SemifieldSeed
