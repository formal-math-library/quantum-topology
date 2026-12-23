/-
Coprime recurrences of two loop modules, one of them rotated.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Bridge

/-!
# Coprime recurrences of two loop modules

The currents of a finite-dimensional loop module satisfy one recurrence.  After a generic rotation
of one module the recurrences of two of them are coprime.
-/

noncomputable section

open Polynomial Finset Filter
open QuantumGroup QuantumGroup.GTL QuantumGroup.QuantumAffine
open scoped Pointwise

namespace StatementNotions.MeromorphicTensor

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

/-- A denominator of the currents is a recurrence of their modes. -/
theorem aeval_x_eq_zero {p : ℂ[X]} (hp : IsCurrentDenominator C q V p) (s : ℤˣ) (i : I) :
    aeval (seqShift (Module.End ℂ V)) p (fun k => Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0 :=
  funext fun k => by
    rw [aeval_seqShift_apply, ← one_mul p]
    exact isGeneratingPoly_iff.1 (hp.2 s i k) 1

/-- **After a generic rotation the recurrences are coprime.** -/
theorem eventually_isCoprime_comp {p e : ℂ[X]} (hp : p.coeff 0 ≠ 0) (he : e ≠ 0) :
    ∀ᶠ s in codiscrete ℂ,
      IsCoprime (p.comp (Polynomial.C (cycExp s)⁻¹ * Polynomial.X)) e := by
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  filter_upwards [eventually_disjoint_cycExp_smul (A := {z | p.IsRoot z}) (B := {z | e.IsRoot z})
    (finite_setOfPred_isRoot hp0) (fun h => hp ((coeff_zero_eq_eval_zero p).trans h))
    (finite_setOfPred_isRoot he)] with s hs
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z => ?_
  by_contra! h
  simp only [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id, eval_comp,
    eval_mul, eval_C, eval_X] at h
  exact Set.disjoint_left.1 hs ⟨(cycExp s)⁻¹ * z, h.1, mul_inv_cancel_left₀ (cycExp_ne_zero s) z⟩
    h.2

end StatementNotions.MeromorphicTensor

end
