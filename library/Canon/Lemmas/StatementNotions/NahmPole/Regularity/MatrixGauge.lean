/-
The algebraic gauge for a principal triple in a matrix group.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Torus
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleEmpty
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.AlgebraicGauge

/-!
# The algebraic gauge for a principal triple

For a principal triple in a compact simple group of unitary matrices the hypotheses of the
algebraic gauge hold, as the Casimir is at least two on the Lie algebra.

## Main results

* `KapustinWitten.StatementNotions.exists_isGaugeMap`: the gauge.
-/

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.StatementNotions

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- The slice operator at a principal triple is injective on the Lie algebra. -/
theorem eq_zero_of_sliceOperator_eq_zero (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (h : sliceOperator t t X = 0) : X = 0 := by
  have h2 := Gauge.two_mul_re_trace_le_casimir hG ht hX
  have hc : ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = 0 := by
    rw [sliceOperator_apply] at h
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    noncomm_ring
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hc] at h2
  simp only [mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero] at h2
  open ComplexOrder in
  have h0 : (0 : ℂ) ≤ (Xᴴ * X).trace := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  obtain ⟨hre, him⟩ := Complex.le_def.1 h0
  refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext ?_ him.symm)
  simp only [Complex.zero_re] at hre ⊢
  linarith

/-- **The algebraic gauge at a principal triple.** -/
theorem exists_isGaugeMap (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) : ∃ δ C k h U K R, IsGaugeMap G t δ C k h U K R := by
  have hmem := fun {X : Matrix n n ℂ} => Gauge.mem_span_lieAlgebra_iff (X := X) hG.isClosed
  have hexp : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), NormedSpace.exp X ∈ G := fun X hX => by
    have h := hmem.1 hX 1
    rwa [one_smul] at h
  exact exists_gaugeMap
    (fun X hX Y hY => hmem.2 (Gauge.commutator_mem_lieAlgebra hG.isClosed (hmem.1 hX) (hmem.1 hY)))
    (fun a => Submodule.subset_span (ht.1 a))
    (fun X hX => eq_zero_of_sliceOperator_eq_zero hG ht hX) hexp
    (fun ξ hξ X hX => hmem.2 (exp_conj_mem_lieAlgebra (hmem.1 hξ) (hmem.1 hX)))

end KapustinWitten.StatementNotions

end
