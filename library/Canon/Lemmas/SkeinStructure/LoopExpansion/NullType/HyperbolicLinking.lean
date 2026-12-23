/-
The determinant of the linking matrix of clasps with their leaves.
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Hyperbolic linking matrices

A matrix on pairs of sites `(a, false)`, `(a, true)` that is zero between the sites `(·, false)`
and joins them to the sites `(·, true)` diagonally, by non-zero entries, has a non-zero
determinant, whatever the entries between the sites `(·, true)`.

## Main results

* `SkeinStructure.det_ne_zero_of_hyperbolic`: the determinant.
-/

noncomputable section

namespace SkeinStructure

open Matrix

variable {R ι α : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α]

/-- **A matrix of blocks `0`, `D`, `D`, `B` with a non-singular diagonal `D`** has a non-zero
determinant. -/
theorem det_ne_zero_of_hyperbolic (M : Matrix ι ι R) (e : ι ≃ α × Bool) (ε : α → R)
    (hε : ∀ a, ε a ≠ 0)
    (h00 : ∀ a b, M (e.symm (a, false)) (e.symm (b, false)) = 0)
    (h01 : ∀ a b, M (e.symm (a, false)) (e.symm (b, true)) = if a = b then ε a else 0)
    (h10 : ∀ a b, M (e.symm (b, true)) (e.symm (a, false)) = if a = b then ε a else 0) :
    M.det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  have hrow : ∀ p : α × Bool,
      ∑ a, (M (e.symm p) (e.symm (a, false)) * x (e.symm (a, false)) +
        M (e.symm p) (e.symm (a, true)) * x (e.symm (a, true))) = 0 := fun p => by
    have hp : ∑ i, M (e.symm p) i * x i = 0 := congrFun hx (e.symm p)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type] at hp
    simp only [Fintype.sum_bool] at hp
    refine (Finset.sum_congr rfl fun a _ => ?_).trans hp
    rw [add_comm]
  have htrue : ∀ a, x (e.symm (a, true)) = 0 := fun a => by
    have := hrow (a, false)
    simp only [h00, h01, zero_mul, zero_add, ite_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at this
    exact (mul_eq_zero.1 this).resolve_left (hε a)
  have hfalse : ∀ a, x (e.symm (a, false)) = 0 := fun a => by
    have := hrow (a, true)
    simp only [h10, htrue, mul_zero, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_left (hε a)
  refine hx0 (funext fun i => ?_)
  obtain ⟨⟨a, _ | _⟩, rfl⟩ := e.symm.surjective i
  · exact hfalse a
  · exact htrue a

end SkeinStructure

end
