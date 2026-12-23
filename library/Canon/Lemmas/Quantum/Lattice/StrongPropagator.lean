/-
Propagators of Hamiltonians that are continuous in norm.
-/
import Canon.Lemmas.Checks.Quantum.StrongPropagator
import Canon.Lemmas.Quantum.Lattice.SpectralFlowBasics

/-!
# Propagators in the strong sense

For a Hamiltonian on a Hilbert space of any dimension that depends continuously on the time, in the
norm of operators, the equation of a propagator holds on every vector exactly when it holds in norm.

* `Checks.Quantum.isStrongPropagator_iff_of_continuousOn`
-/

open Set Quantum.SpectralFlow

namespace Checks.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ℝ → H →L[ℂ] H} {s : ℝ} {U : ℝ → H →L[ℂ] H}

/-- Operators with a propagator in the strong sense are self-adjoint. -/
theorem IsStrongPropagator.isSelfAdjoint (h : IsStrongPropagator D s U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsSelfAdjoint (D t) := by
  have hU : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x y, inner ℂ (U r x) (U r y) = inner ℂ x y := fun r hr x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem (h.mem_unitary r hr),
      one_apply_eq_self]
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => ?_
  have hs (z : H) : U t (star (U t) z) = z :=
    DFunLike.congr_fun (Unitary.mul_star_self_of_mem (h.mem_unitary t ht)) z
  have h1 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one t ht)
    ((h.hasDerivWithinAt (star (U t) x) t ht).inner ℂ (h.hasDerivWithinAt (star (U t) y) t ht))
    ((hasDerivWithinAt_const t _ (inner ℂ (star (U t) x) (star (U t) y))).congr
      (fun r hr => hU r hr _ _) (hU t ht _ _))
  rw [hs, hs, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, Complex.conj_I]
    at h1
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  linear_combination h1

/-- **The two senses of the equation of a propagator** agree for a Hamiltonian that is continuous in
norm: it holds on every vector exactly when it holds for the operators. -/
theorem isStrongPropagator_iff_of_continuousOn (hD : ContinuousOn D (Icc 0 1)) :
    IsStrongPropagator D s U ↔ IsPropagator D s U := by
  refine ⟨fun h => ?_, isStrongPropagator_of_isPropagator⟩
  obtain ⟨V, hV, -⟩ := exists_isPropagator hD (fun t ht => h.isSelfAdjoint ht) h.mem_Icc
  have he : EqOn U V (Icc 0 1) :=
    h.eqOn (fun t ht => h.isSelfAdjoint ht) (isStrongPropagator_of_isPropagator hV)
  exact ⟨h.mem_Icc, h.mem_unitary, h.apply_self, fun t ht => by
    rw [he ht]
    exact (hV.hasDerivWithinAt t ht).congr he (he ht)⟩

end Checks.Quantum
