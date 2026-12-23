import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorTower

/-!
# A tower tensored with its bottom level

The constant tower on the bottom level of a tower `A` on the space of its trace is a tower of
index one on the same space, with the same trace vector.

## Main definitions

* `FarTopology.Subfactor.constantLevel A`: the constant tower on the bottom level of `A`.
-/

open scoped InnerProductSpace
open SmallIndexSubfactors VonNeumannAlgebra

namespace FarTopology.Subfactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : VectorTower E)

/-- The constant tower on the bottom level of `A`, every Jones projection being the identity. -/
noncomputable def constantLevel : VectorTower E where
  level _ := A.level 0
  proj k := if k = 0 then 0 else 1
  tr := A.tr
  vec := A.vec
  tr_eq := A.tr_eq
  algebraic := by
    refine ⟨fun _ => le_rfl, A.algebraic.tr_one, fun _ => A.algebraic.tr_mul_comm 0,
      fun _ => A.algebraic.2.2.2.1 0, if_pos rfl, fun k => ?_,
      fun k x hx => ⟨x, hx, fun _ _ => rfl, ?_⟩, fun k => ?_, fun k x _ => ?_⟩
    · simp only [Nat.add_one_ne_zero, if_false]
      exact IsStarProjection.one _
    · simp only [Nat.add_one_ne_zero, if_false, one_mul, mul_one]
    · simp only [Nat.add_one_ne_zero, if_false, mul_one]
      refine le_antisymm (Submodule.span_le.2 ?_) fun z hz =>
        Submodule.subset_span ⟨z, hz, 1, one_mem _, (mul_one z).symm⟩
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact (A.level 0).toStarSubalgebra.mul_mem hx hy
    · simp only [Nat.add_one_ne_zero, one_ne_zero, if_false, mul_one]
      rw [A.algebraic.tr_one, one_mul]

end FarTopology.Subfactor
