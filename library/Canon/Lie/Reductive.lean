import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Reductive Lie algebras

A Lie algebra of finite dimension over a field of characteristic zero is reductive when its
radical, the largest solvable ideal, is its centre.  Semisimple Lie algebras, abelian Lie
algebras and the Lie algebra of all square matrices of a given size are reductive.

## Main definitions

* `LieAlgebra.IsReductive k g`: the Lie algebra `g` over the field `k` is reductive.
-/

namespace LieAlgebra

/-- The Lie algebra `g` over a field `k` of characteristic zero is **reductive**: it has finite
dimension over `k`, and its radical, the largest solvable ideal of `g`, is equal to the centre
of `g`.

See more: kirillov-jr-lie-groups-lie-algebras p.73
See more: kirillov-jr-lie-groups-lie-algebras p.67
Convention: finite dimension over a field of characteristic zero, which the source assumes of all its Lie algebras, is part of the notion; a Lie algebra of infinite dimension is not reductive. -/
def IsReductive (k : Type*) [Field k] [CharZero k] (g : Type*) [LieRing g] [LieAlgebra k g] :
    Prop :=
  Module.Finite k g ∧ radical k g = center k g

end LieAlgebra
