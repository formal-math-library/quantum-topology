/-
Restriction of the quantized coordinate ring of `SL_n` to groups of diagonal matrices.
-/
import Canon.QuantumGroup.OqSL
import Canon.Lemmas.QuantumMatrix.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Diagonal matrices in quantum `SL_n`

Let `d i` be elements of sum zero of a commutative monoid `X`, written additively.  The map from
`O_q(SL_n)` to the monoid algebra of `X` with `x i j ↦ 0` for `i ≠ j` and `x i i ↦ e^(d i)` is one
of bialgebras.

## Main results

* `Published3.Links.OqSLDiagonal.rel`: the diagonal matrix satisfies the relations.
* `Published3.Links.OqSLDiagonal.counit_comp`, `Published3.Links.OqSLDiagonal.map_comp_comul`: the
  map respects the coalgebra structures.
-/

open QuantumGroup
open scoped TensorProduct

universe u v

namespace Published3.Links.OqSLDiagonal

variable {R : Type u} [CommRing R] (q : Rˣ) {n : ℕ} {X : Type v} [AddCommMonoid X] {d : Fin n → X}

/-- A diagonal matrix of characters of product one satisfies the relations of `O_q(SL_n)`. -/
theorem rel (hd : ∑ i, d i = 0) ⦃a b : AddMonoidAlgebra R X⦄
    (h : Rel q (fun i j => if i = j then AddMonoidAlgebra.single (d i) (1 : R) else 0) a b) :
    a = b := by
  have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, AddMonoidAlgebra.single (d i) (1 : R) =
      AddMonoidAlgebra.single (∑ i ∈ s, d i) 1 := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert i s hi h => rw [Finset.prod_insert hi, Finset.sum_insert hi, h,
        AddMonoidAlgebra.single_mul_single, one_mul]
  refine rel_diagonal q _ (fun i j => mul_comm _ _) ?_ h
  rw [List.prod_ofFn, hprod, hd, AddMonoidAlgebra.one_def]

/-- The counits agree. -/
theorem counit_comp (hd : ∑ i, d i = 0) :
    (Bialgebra.counitAlgHom R (AddMonoidAlgebra R X)).comp (OqSL.lift _ (rel q hd)) =
      Bialgebra.counitAlgHom R (OqSL R q n).1 := by
  apply OqSL.hom_ext
  intro i j
  rw [AlgHom.comp_apply, OqSL.lift_x, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
    OqSL.coalgebra_counit_x]
  split_ifs <;> simp

/-- The comultiplications agree. -/
theorem map_comp_comul (hd : ∑ i, d i = 0) :
    (Algebra.TensorProduct.map (OqSL.lift _ (rel q hd)) (OqSL.lift _ (rel q hd))).comp
        (Bialgebra.comulAlgHom R (OqSL R q n).1) =
      (Bialgebra.comulAlgHom R (AddMonoidAlgebra R X)).comp (OqSL.lift _ (rel q hd)) := by
  apply OqSL.hom_ext
  intro i j
  rw [AlgHom.comp_apply, AlgHom.comp_apply, OqSL.lift_x, Bialgebra.comulAlgHom_apply,
    Bialgebra.comulAlgHom_apply, OqSL.coalgebra_comul_x, map_sum]
  simp only [Algebra.TensorProduct.map_tmul, OqSL.lift_x]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg (Ne.symm hb), TensorProduct.zero_tmul])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  · rw [if_neg hij, map_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hib : i = b
    · rw [← hib, if_neg hij, TensorProduct.tmul_zero]
    · rw [if_neg hib, TensorProduct.zero_tmul]

end Published3.Links.OqSLDiagonal
