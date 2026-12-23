import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar
import Canon.Published3.YangBaxter.CloseStrands

/-!
# The cut of a tensor power at its first strand

`Canon.QHolonomicity.WeightModule.cutEntry` closes all positions of a tensor power but the first,
each with the weight `(-A²) ^ (-wt)`.  `Published3.YangBaxter.closeStrands` closes the last strands
of an operator with endomorphisms of the module.  For the diagonal endomorphism with these weights
the first is a diagonal entry of the second.

## Main results

* `Published3.Links.closeStrands_eq_cutEntry`
-/

open Matrix

namespace Published3.Links

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

open Canon.QHolonomicity in
/-- **The cut at the first strand.** Closing all strands but the first with the endomorphism that
multiplies a basis vector of weight `w` by `(-A²) ^ (-w)` leaves an operator whose diagonal entries
are the cut entries. -/
theorem closeStrands_eq_cutEntry (A : Kˣ) (M : WeightModule K ι) {n : ℕ}
    (X : Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K) (a : Fin 1 → ι) :
    YangBaxter.closeStrands
        (fun _ : Fin n => diagonal fun i => (((-A ^ 2) ^ (-M.wt i) : Kˣ) : K))
        (X.submatrix (· ∘ Fin.cast (add_comm n 1)) (· ∘ Fin.cast (add_comm n 1))) a a =
      M.cutEntry A X (a 0) := by
  have happend : ∀ x : Fin n → ι,
      Fin.append a x ∘ Fin.cast (add_comm n 1) = Fin.cons (a 0) x := fun x => by
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.append_left a x 0
    | succ i =>
      rw [Fin.cons_succ, ← Fin.append_right a x i]
      exact congrArg (Fin.append a x) (Fin.ext (by simp [add_comm]))
  simp only [YangBaxter.closeStrands, of_apply, submatrix_apply, happend, WeightModule.cutEntry]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · rw [WeightModule.wt_power, mul_comm, ← Finset.sum_neg_distrib]
    simp only [diagonal_apply_eq]
    rw [← Units.coe_prod]
    congr 2
    exact (map_sum (zmultiplesHom (Additive Kˣ) (Additive.ofMul (-A ^ 2))) _ _).symm
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hy
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) (diagonal_apply_ne _ ht))

end Published3.Links
