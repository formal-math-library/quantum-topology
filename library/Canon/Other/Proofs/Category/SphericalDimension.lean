import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The dimension of a spherical category

For a semisimple spherical category over any field the dimension is the sum of the squares of the
dimensions of the simple objects. Over an algebraically closed field it is the global dimension of
the underlying fusion category, so it does not depend on the spherical structure. Ribbon categories
are spherical, so the notion applies to them.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasScalarEnd_o k (𝟙_ C)] [RightRigidCategory C] [PivotalCategory C]
  [Finite (SimpleClass C)]

/-- The dimension of a spherical category with finitely many classes of simple objects: the sum of
the squares of the dimensions of one simple object from each class.


-/
noncomputable def sphericalDim [IsSpherical C] : k :=
  haveI := Fintype.ofFinite (SimpleClass C)
  ∑ s : SimpleClass C, qdim k s.rep ^ 2

end Canon
