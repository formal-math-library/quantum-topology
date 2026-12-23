import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.DoubleDual

/-!
# Squared norms and the global dimension of a fusion category

For a simple object `X` of a fusion category over an algebraically closed field there is an
isomorphism `ψ : X ≅ Xᘁᘁ`, unique up to a scalar, so that the product of the left trace of `ψ`
and the right trace of its inverse does not depend on it. The global dimension is the sum of
these numbers over the isomorphism classes of simple objects.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The product of the left trace of an isomorphism `ψ : X ≅ Xᘁᘁ` and the right trace of its
inverse, read as a scalar: the number `d₊(X) d₋(X)` that the choice `ψ` gives.


-/
noncomputable def squaredNormOf {X : C} (ψ : X ≅ (Xᘁ)ᘁ) : k :=
  endScalar k (leftQuantumTrace ψ.hom) * endScalar k (rightQuantumTrace ψ.inv)

/-- The squared norm of a simple object of a fusion category: the product of the two traces that
an isomorphism with the double dual gives.


-/
noncomputable def squaredNorm [IsAlgClosed k] (X : C) [Simple X] : k :=
  squaredNormOf k (nonempty_doubleDual_iso k X).some

variable (C)

/-- The global dimension of a fusion category: the sum of the squared norms of its simple objects,
one from each isomorphism class.


-/
noncomputable def globalDim [IsAlgClosed k] : k :=
  letI := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  letI := Fintype.ofFinite (SimpleClass C)
  ∑ s : SimpleClass C, squaredNorm k s.rep

end Canon
