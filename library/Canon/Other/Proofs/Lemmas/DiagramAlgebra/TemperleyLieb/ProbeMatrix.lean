import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixCounting
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixLeading

/-!
# The matrix of the probes of a graph

The states of a graph pair through the projections to no strands on the edges: each row of strands
is cut and closed on both sides by matchings, weighted by the inverse of their Gram matrix. At a
transcendental loop value this pairing is non-degenerate, as its leading coefficients in the loop
value form an integer matrix of determinant one.
-/

noncomputable section

open Function

namespace Canon.TL

variable {V E : Type*} [Fintype E] (endPoint : E × Bool → V) {deg : V → ℕ}
  (ports : ∀ v, Fin (deg v) ≃ {x : E × Bool // endPoint x = v}) (N : ℕ)
  {K : Type*} [Field K] (δ : K)

/-- The pairing of two states: the sum over the matchings closing the row of each edge at its two
ends, with the entries of the inverse Gram matrices as weights, of the loop value to the number
of cycles. -/
def probeMatrix : Matrix (GraphState endPoint ports N) (GraphState endPoint ports N) K :=
  open Classical in
  Matrix.of fun s t => ∑ m : ∀ e, PlanarMatching 0 (rowSize s t e),
    ∑ m' : ∀ e, PlanarMatching 0 (rowSize s t e),
      (∏ e, (gramMatrix δ (rowSize s t e))⁻¹ (m e) (m' e)) * δ ^ probeCycles s t m m'

variable {endPoint ports N δ}

open Classical in
/-- Combinations in the rows of the edges whose parts with given matchings at the two ends weigh
`c` times the entries of the inverse Gram matrices pair two states to `c ^ |E|` times the entry of
their pairing. -/
theorem sum_prod_eq_probeMatrix (s t : GraphState endPoint ports N) {κ : E → Type*}
    [∀ e, Fintype (κ e)] (coef : ∀ e, κ e → K) (circles : ∀ e, κ e → ℕ)
    (m m' : ∀ e, κ e → PlanarMatching 0 (rowSize s t e)) (c : K)
    (h : ∀ e D D', (∑ i : κ e,
      if m e i = D ∧ m' e i = D' then coef e i * δ ^ circles e i else 0) =
        c * (gramMatrix δ (rowSize s t e))⁻¹ D D') :
    ∑ i : ∀ e, κ e, (∏ e, coef e (i e)) *
        δ ^ ((∑ e, circles e (i e)) +
          probeCycles s t (fun e => m e (i e)) (fun e => m' e (i e))) =
      c ^ Fintype.card E * probeMatrix endPoint ports N δ s t := by
  classical
  have hexp : ∀ D D' : ∀ e, PlanarMatching 0 (rowSize s t e),
      c ^ Fintype.card E * ((∏ e, (gramMatrix δ (rowSize s t e))⁻¹ (D e) (D' e)) *
        δ ^ probeCycles s t D D') =
      ∑ i : ∀ e, κ e, if (fun e => m e (i e)) = D ∧ (fun e => m' e (i e)) = D' then
        (∏ e, coef e (i e)) * δ ^ ((∑ e, circles e (i e)) +
          probeCycles s t (fun e => m e (i e)) (fun e => m' e (i e))) else 0 := fun D D' => by
    rw [← mul_assoc, ← Finset.card_univ, Finset.pow_card_mul_prod,
      ← Finset.prod_congr rfl fun e _ => h e (D e) (D' e), Finset.prod_univ_sum, Finset.sum_mul,
      Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (fun e => m e (i e)) = D ∧ (fun e => m' e (i e)) = D'
    · rw [if_pos hi, Finset.prod_congr rfl fun e _ =>
        if_pos ⟨congrFun hi.1 e, congrFun hi.2 e⟩, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hi.1, hi.2, pow_add, mul_assoc]
    · rw [if_neg hi]
      obtain ⟨e, he⟩ : ∃ e, ¬(m e (i e) = D e ∧ m' e (i e) = D' e) := by
        by_contra hc
        push Not at hc
        exact hi ⟨funext fun e => (hc e).1, funext fun e => (hc e).2⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he), zero_mul]
  symm
  simp only [probeMatrix, Matrix.of_apply, Finset.mul_sum]
  calc _ = ∑ D : ∀ e, PlanarMatching 0 (rowSize s t e),
        ∑ D' : ∀ e, PlanarMatching 0 (rowSize s t e), ∑ i : ∀ e, κ e,
          if (fun e => m e (i e)) = D ∧ (fun e => m' e (i e)) = D' then
            (∏ e, coef e (i e)) * δ ^ ((∑ e, circles e (i e)) +
              probeCycles s t (fun e => m e (i e)) (fun e => m' e (i e))) else 0 := by
        exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun D' _ => hexp D D'
    _ = _ := by
        rw [Finset.sum_congr rfl fun D _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single fun e => m e (i e), Finset.sum_eq_single fun e => m' e (i e)]
        · simp
        all_goals intros; simp_all [eq_comm]

variable [Fintype V] [DecidableEq V] [DecidableEq E]

/-- At a transcendental loop value the pairing of the states is non-degenerate. -/
theorem det_probeMatrix_ne_zero (hδ : Injective (Polynomial.aeval (R := ℤ) δ)) :
    (probeMatrix endPoint ports N δ).det ≠ 0 := by
  classical
  refine fun h => det_sum_gramMatrix_inv_ne_zero hδ (fun s t e => rowSize s t e)
    (fun s t => probeCycles (endPoint := endPoint) (ports := ports) (N := N) s t)
    (fun s t m m' => (two_mul_probeCycles_le_and_eq_iff s t m m').1) ?_ ?_
  · rw [show (Matrix.of _) = leadingCount endPoint ports N from ?_, det_leadingCount]
    · exact one_ne_zero
    ext s t
    simp [leadingCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · convert h using 3
    ext s t
    simp only [probeMatrix, Matrix.of_apply]
    convert rfl

end Canon.TL
