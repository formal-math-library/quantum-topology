import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# The line of the highest weight under parabolic subgroups

Let `l` be a cocharacter of a maximal torus that is not positive on the simple roots and negative on
one of them. In the representation of this simple root the highest weight has the lowest value of
`l`. So it splits off as a quotient under the attractor of `l`, and as a summand under the fixed
points of `l`.

## Main results

* `HopfAlgebra.CellDatum.FundamentalRep.mem_grading`: the coefficients are homogeneous.
* `HopfAlgebra.CellDatum.FundamentalRep.mk_attractor_eq_zero`,
  `HopfAlgebra.CellDatum.FundamentalRep.mk_fixed_eq_zero`: those that vanish on the subgroups.
-/

noncomputable section

universe u

open Multiplicative (ofAdd)
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace FDComod.IsComatrix

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H] {n : ℕ}
  {c : Fin (n + 1) → Fin (n + 1) → H} (hc : IsComatrix (k := k) c) (h : ∀ p : Fin n, c 0 p.succ = 0)

include hc h

/-- The first diagonal entry of a matrix of coefficients whose first row has no other entries. -/
theorem zero_zero : IsComatrix (k := k) fun _ _ : Fin 1 ↦ c 0 0 :=
  ⟨fun _ _ ↦ by simp [hc.1, Fin.sum_univ_succ, h], fun p q ↦ by simp [hc.2, Subsingleton.elim p q]⟩

/-- The other rows and columns of a matrix of coefficients whose first row has no other entries. -/
theorem succ_succ : IsComatrix (k := k) fun p q : Fin n ↦ c p.succ q.succ :=
  ⟨fun _ _ ↦ by simp [hc.1, Fin.sum_univ_succ, h], fun _ _ ↦ by simp [hc.2]⟩

end FDComod.IsComatrix

namespace HopfAlgebra.CellDatum.FundamentalRep

variable {k H X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base} {i : ι} {n : ℕ}
  (V : D.FundamentalRep b i n)

/-- **The coefficients are homogeneous** for the conjugation by the torus. -/
theorem mem_grading (p q : Fin (n + 1)) :
    V.c p q ∈ (innerAction D.torus).grading (V.weight p - V.weight q) := by
  rw [CharacterAction.mem_grading]
  let t := AddMonoidAlgebra.of H X
  have ht : pointMatrix V.c (D.tor t)⁻¹ = Matrix.diagonal fun p ↦ t (ofAdd (-V.weight p)) := by
    refine left_inv_eq_right_inv (a := pointMatrix V.c (D.tor t)) ?_ ?_
    · rw [← pointMatrix_mul V.isComatrix, inv_mul_cancel, pointMatrix_one V.isComatrix]
    · rw [D.pointMatrix_tor V.torus_c, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ by
        rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one])
  change pointMatrix V.c (D.tor t * CharacterAction.genericPoint * (D.tor t)⁻¹) p q = _
  rw [pointMatrix_mul V.isComatrix, pointMatrix_mul V.isComatrix, ht,
    D.pointMatrix_tor V.torus_c, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change AddMonoidAlgebra.single (V.weight p) (1 : H) * AddMonoidAlgebra.single 0 (V.c p q) *
    AddMonoidAlgebra.single (-V.weight q) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    mul_one, sub_eq_add_neg]

variable {l : X →+ ℤ} (hl : ∀ j ∈ b.support, l (D.P.root j) ≤ 0) (hi : i ∈ b.support)
  (hli : l (D.P.root i) < 0) (p : Fin n)

include hl hi hli

/-- The cocharacter has its lowest value on the highest weight. -/
theorem lt_weight_succ : l (V.weight 0) < l (V.weight p.succ) := by
  obtain ⟨m, hm, h⟩ := V.exists_eq_add p.succ (Fin.succ_ne_zero p)
  rw [h, map_add, map_sum, add_lt_iff_neg_left]
  refine Finset.sum_neg' (fun j hj ↦ ?_) ⟨i, hi, ?_⟩
  · rw [map_nsmul]
    exact nsmul_nonpos (hl j hj) _
  · rw [map_nsmul]
    exact nsmul_neg hli hm.ne'

/-- Under the attractor the highest weight has no entries in the other columns. -/
theorem mk_attractor_eq_zero :
    Ideal.Quotient.mk (attractorIdeal (innerAction D.torus) l) (V.c 0 p.succ) = 0 :=
  mk_eq_zero_of_neg _ l (V.mem_grading 0 p.succ) (by
    have := V.lt_weight_succ hl hi hli p
    rw [map_sub]
    omega)

/-- Under the fixed points the highest weight has no entries in the other columns and rows. -/
theorem mk_fixed_eq_zero :
    Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) (V.c 0 p.succ) = 0 ∧
      Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) (V.c p.succ 0) = 0 := by
  have := V.lt_weight_succ hl hi hli p
  constructor
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, by rw [map_sub]; omega,
      V.mem_grading 0 p.succ⟩)
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, by rw [map_sub]; omega,
      V.mem_grading p.succ 0⟩)

end HopfAlgebra.CellDatum.FundamentalRep

end
