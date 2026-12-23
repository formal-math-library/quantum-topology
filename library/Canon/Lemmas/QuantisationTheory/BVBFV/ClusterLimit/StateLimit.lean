/-
The cluster limit of the coefficients of a Feynman state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GraphLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise

/-!
# The cluster limit of a state

If the weight of every graph of a class tends to its weight for the gauge data, so does every
coefficient of the sum over the class; for the class of all graphs this is the Feynman state.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.graphClassState`: the state with graphs of a class only.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_seriesCoefficient_graphClassState`
* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_seriesCoefficient_feynmanState`

This file contains lemmas and auxiliary definitions only.
-/

open Filter BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N}

open Classical in
/-- The Feynman state with the graphs of the class `C` only. -/
def graphClassState (V : Interaction (n + 1) P.M ι) (G : GaugeData (n + 1) P.M P.N)
    (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop) :
    List (G.variables ι).Point → StateRing := fun l =>
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ •
    ∑ τ : Fin k → V.Monomial,
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        if C k τ l Γ then graphWeight V G P.orientation P.boundaryOrientation τ l Γ else 0

/-- For the class of all graphs this is the Feynman state. -/
theorem graphClassState_true :
    graphClassState V G (fun _ _ _ _ => True) =
      feynmanState V G P.orientation P.boundaryOrientation := by
  funext l
  exact congrArg PowerSeries.mk (funext fun k => congrArg _ (Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun Γ _ => if_pos trivial))

open Classical in
/-- The coefficients of the state for gauge data with other forms, as sums over the same graphs. -/
theorem seriesCoefficient_graphClassState
    (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop) (η) (χ) (χ')
    (l : List (G.variables ι).Point) (K : ℕ) (e : ℤ) :
    seriesCoefficient K e (graphClassState V (G.withForms η χ χ') C l) = (K.factorial : ℂ)⁻¹ *
      ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        if C K τ l Γ then (graphWeight V (G.withForms η χ χ') P.orientation P.boundaryOrientation
          τ l Γ).coeff e else 0 := by
  simp only [seriesCoefficient, graphClassState, PowerSeries.coeff_mk,
    AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => Finset.sum_congr (@Finset.filter_congr _ _ _
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) _ fun Γ _ =>
      isGraph_withForms (G := G) η χ χ') fun Γ _ => ?_)
  split_ifs <;> rfl

/-- **The coefficients tend** when those of the weights of the graphs of the class do. -/
theorem tendsto_seriesCoefficient_graphClassState (D : GaugeWidth G)
    (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop)
    {l : List (G.variables ι).Point} (K : ℕ) (e : ℤ)
    (hweight : ∀ (τ : Fin K → V.Monomial) Γ, IsGraph V G τ l Γ → C K τ l Γ → ∀ d : ℤ,
      Tendsto
        (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
        (𝓝[>] 0) (𝓝 ((graphWeight V G P.orientation P.boundaryOrientation τ l Γ).coeff d))) :
    Tendsto (fun h => seriesCoefficient K e (graphClassState V (D.data h) C l)) (𝓝[>] 0)
      (𝓝 (seriesCoefficient K e (graphClassState V G C l))) := by
  classical
  rw [show graphClassState V G C l = graphClassState V (G.withForms G.eta G.chi G.chiDual) C l
    from rfl]
  simp only [seriesCoefficient_graphClassState]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun τ _ => tendsto_finsetSum _ fun Γ hΓ => ?_)
  by_cases hC : C K τ l Γ
  · simp only [if_pos hC]
    exact hweight τ Γ (Finset.mem_filter.1 hΓ).2 hC e
  · simp only [if_neg hC]
    exact tendsto_const_nhds

/-- **The coefficients of the Feynman state tend** when those of all weights do. -/
theorem tendsto_seriesCoefficient_feynmanState (D : GaugeWidth G)
    {l : List (G.variables ι).Point} (K : ℕ) (e : ℤ)
    (hweight : ∀ (τ : Fin K → V.Monomial) Γ, IsGraph V G τ l Γ → ∀ d : ℤ,
      Tendsto
        (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
        (𝓝[>] 0) (𝓝 ((graphWeight V G P.orientation P.boundaryOrientation τ l Γ).coeff d))) :
    Tendsto (fun h => seriesCoefficient K e
        (feynmanState V (D.data h) P.orientation P.boundaryOrientation l)) (𝓝[>] 0)
      (𝓝 (seriesCoefficient K e (feynmanState V G P.orientation P.boundaryOrientation l))) := by
  simp only [← graphClassState_true]
  exact tendsto_seriesCoefficient_graphClassState D (fun _ _ _ _ => True) K e
    fun τ Γ hΓ _ => hweight τ Γ hΓ

end QuantisationTheory.BVBFV.ClusterLimit

end
