import Canon.Other.Proofs.AlgebraicGroup.Representation
import Mathlib.RingTheory.FiniteType

/-!
# Reductive groups in characteristic zero

Over a field of characteristic zero an algebraic group has reductive identity component exactly
when it is linearly reductive: all its finite-dimensional representations are completely reducible.
-/

open CategoryTheory TensorProduct

namespace Canon

universe u

namespace AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- A submodule is invariant if each `g` in `G(R)` carries its extension of scalars to `R` into
itself. -/
def IsInvariant (V : AlgebraicRep G) (W : Submodule k V.module) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R), ∀ x ∈ W.baseChange R, V.action R g x ∈ W.baseChange R

end AlgebraicRep

/-- The affine group scheme with coordinate ring `O` over a field of characteristic zero is a
reductive algebraic group: `O` is a finitely generated algebra and every finite-dimensional
representation is completely reducible, every invariant subspace having an invariant complement.


-/
structure IsReductive (k : Type u) [Field k] [CharZero k] (O : Type u) [CommRing O]
    [HopfAlgebra k O] : Prop where
  /-- The group is of finite type. -/
  finiteType : Algebra.FiniteType k O
  /-- Finite-dimensional representations are completely reducible. -/
  exists_invariant_complement (V : AlgebraicRep (affineGroupPoints k O))
    [Module.Finite k V.module] (W : Submodule k V.module) :
    V.IsInvariant W → ∃ W' : Submodule k V.module, V.IsInvariant W' ∧ IsCompl W W'

end Canon
