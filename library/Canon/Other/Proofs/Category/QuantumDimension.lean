import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Pivotal

/-!
# Quantum dimensions as scalars
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasScalarEnd_o k (𝟙_ C)] [RightRigidCategory C] [PivotalCategory C]

/-- The dimension of an object of a pivotal category as a scalar: the element of `k` by which its
categorical dimension acts on the tensor unit.

-/
noncomputable def qdim (X : C) : k :=
  endScalar k (catDim X)

end Canon
