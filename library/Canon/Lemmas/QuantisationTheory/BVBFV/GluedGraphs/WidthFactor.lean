/-
The constant factors of the states at small widths.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.SeriesLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.StateWindow
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.VacuumMaster

/-!
# The constant factors of the states at small widths

The state is its value on no variables times the graphs without closed clusters.  The constant
factor starts with one, has its powers of `ħ` in one window for all gauge data on the variables
and, the monomials having at least three fields, has at most twice as many vertices as powers of
`ħ`: a vacuum graph has no free field, so `3 k ≤ 2 E`.

So the quotients of the constant factor of gauge data by those at small widths have a generalised
limit of this kind.

## Main results

* `QuantisationTheory.BVBFV.hasOrderBound_feynmanState_nil`: the bound of the vacuum series.
* `QuantisationTheory.BVBFV.exists_isQuotientLimit_feynmanState`: generalised limits of quotients.
-/

open Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open QuantisationTheory.BVBFV.ClusterLimit QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Vacuum

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **The vacuum series has at most twice as many vertices as powers of `ħ`**, when the monomials
have at least three fields. -/
theorem hasOrderBound_feynmanState_nil (hV : ∀ t, 3 ≤ V.arity t) :
    HasOrderBound 0 (feynmanState V G oM oN []) := by
  classical
  intro K e he
  rw [feynmanState, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul he)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hτ
  obtain ⟨Q, hQ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  rw [graphWeight, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  have hE := (ite_ne_right_iff.1 hne).1
  have hb : IsEmpty (Fin (boundaryCount G ([] : List (G.variables ι).Point))) :=
    inferInstanceAs (IsEmpty (Fin 0))
  -- every insertion is on an edge
  have hall : (Finset.univ.filter fun h => (Q h).isLeft) = Finset.univ :=
    Finset.filter_true_of_mem fun h _ => by
      rcases Q h with g | a
      exacts [rfl, a.elim0]
  have hdvd := Union.two_dvd_card_edges (Finset.mem_filter.1 hQ).2
  rw [hall, Finset.card_univ] at hdvd
  rw [edgeCount, hall, Finset.card_univ, Fintype.sum_empty] at hE
  have hcard : ∑ v, V.arity (τ v) ≤ Fintype.card (HalfEdge V G τ []) := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Nat.le_add_right _ _
  have h3 : K * 3 ≤ ∑ v, V.arity (τ v) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun v => V.arity (τ v)) 3 fun v _ => hV _
  omega

/-- The vacuum series starts with one. -/
theorem constantCoeff_feynmanState_nil :
    PowerSeries.constantCoeff (feynmanState V G oM oN []) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    FieldTheoryResults.BVBFV.coeff_zero_feynmanState_empty]

end Vacuum

/-- **The quotients of the vacuum series by those of a family of gauge data have generalised
limits**, which start with one and have at most twice as many vertices as powers of `ħ`. -/
theorem exists_isQuotientLimit_feynmanState {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type}
    {V : Interaction (n + 1) P.M ι} {G : GaugeData (n + 1) P.M P.N} (D : GaugeWidth G)
    (h3 : ∀ t, 3 ≤ V.arity t) :
    ∃ z, IsQuotientLimit (𝓝[>] 0)
        (fun h => feynmanState V (D.data h) P.orientation P.boundaryOrientation [])
        (feynmanState V G P.orientation P.boundaryOrientation []) z ∧
      PowerSeries.constantCoeff z = 1 ∧ HasOrderBound 0 z :=
  exists_isQuotientLimit (w := stateWindow V G [])
    (fun h k _ he => seriesCoefficient_feynmanState_eq_zero
      ((stateWindow_withForms V G (D.eta h) (D.chi h) (D.chiDual h) [] k).symm ▸ he))
    (fun _ => constantCoeff_feynmanState_nil) constantCoeff_feynmanState_nil
    (fun _ => hasOrderBound_feynmanState_nil h3) (hasOrderBound_feynmanState_nil h3)

end QuantisationTheory.BVBFV

end
