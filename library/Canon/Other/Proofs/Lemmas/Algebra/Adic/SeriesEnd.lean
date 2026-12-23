import Canon.Other.Proofs.Lemmas.Algebra.Adic.Eval
import Canon.Other.Proofs.Lemmas.Algebra.SeriesEnd

/-!
# Values of series on extended modules

On a module identified with `k⟦X⟧ ⊗ M`, where an algebra acts by extensions of endomorphisms of
`M`, the `X`-adic value of a series over the algebra is the action of the series of these
endomorphisms.

## Main results

* `Canon.seriesEnd_eq_sum_add`: the partial sums of the action of a series.
* `Canon.adicEval_eq_conj_seriesEnd`: the identification.
-/

open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Canon

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [Module.Free k M]
  [Module.Finite k M]

/-- The series `X` acts as the multiplication by `X`. -/
theorem seriesEnd_X : seriesEnd k M PowerSeries.X = (PowerSeries.X : PowerSeries k) • 1 :=
  LinearMap.ext fun x => tensorCoeff_ext fun m => by
    rw [tensorCoeff_seriesEnd, LinearMap.smul_apply, Module.End.one_apply, tensorCoeff_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [PowerSeries.coeff_X]
    split_ifs <;> simp

/-- The action of a series is that of its first terms and a multiple of a power of `X`. -/
theorem seriesEnd_eq_sum_add (N : ℕ) : ∀ v : PowerSeries (Module.End k M),
    seriesEnd k M v = (∑ m ∈ range N, (PowerSeries.X : PowerSeries k) ^ m •
        (PowerSeries.coeff m v).baseChange (PowerSeries k)) +
      (PowerSeries.X : PowerSeries k) ^ N •
        seriesEnd k M (PowerSeries.mk fun n => PowerSeries.coeff (n + N) v) := by
  induction N with
  | zero =>
    intro v
    rw [Finset.sum_range_zero, zero_add, pow_zero, one_smul]
    exact congrArg _ (PowerSeries.ext fun n => by simp)
  | succ N ih =>
    intro v
    conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const v]
    rw [map_add, map_mul, seriesEnd_X, seriesEnd_C, mul_smul_comm, mul_one,
      ih (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) v), Finset.sum_range_succ',
      pow_zero, one_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply, smul_add,
      Finset.smul_sum, smul_smul, ← pow_succ']
    simp only [smul_smul, ← pow_succ', PowerSeries.coeff_mk, add_assoc, add_left_comm, add_comm]

variable {A : Type*} [Ring A] [Algebra k A] {E : Type*} [AddCommGroup E]
  [Module (PowerSeries k) E] [Algebra k (Module.End (PowerSeries k) E)]
  [IsScalarTower k (PowerSeries k) (Module.End (PowerSeries k) E)]
  [Module.Free (PowerSeries k) (Module.End (PowerSeries k) E)]
  [Module.Finite (PowerSeries k) (Module.End (PowerSeries k) E)]

/-- The value of a series is the action of the series of endomorphisms. -/
theorem adicEval_eq_conj_seriesEnd (π : A →ₐ[k] Module.End (PowerSeries k) E)
    (ρ : A →ₐ[k] Module.End k M) (d : (PowerSeries k ⊗[k] M) ≃ₗ[PowerSeries k] E)
    (h : ∀ a, π a = d.conj ((ρ a).baseChange (PowerSeries k))) (u : PowerSeries A) :
    adicEval π u = d.conj (seriesEnd k M (PowerSeries.map ρ.toRingHom u)) := by
  rw [adicEval_apply]
  refine (adicSum_unique (k := k) (fun m => π (PowerSeries.coeff m u)) fun N => ?_).symm
  refine ⟨d.conj (seriesEnd k M (PowerSeries.mk fun n =>
    PowerSeries.coeff (n + N) (PowerSeries.map ρ.toRingHom u))), ?_⟩
  conv_lhs => arg 1; rw [seriesEnd_eq_sum_add N]
  rw [map_add, map_sum, map_smul]
  simp only [map_smul, h, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact add_sub_cancel_left _ _

end Canon

end
