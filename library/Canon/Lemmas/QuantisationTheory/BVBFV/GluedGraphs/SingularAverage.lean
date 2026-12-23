/-
The average of the state of arbitrary forms along a reduction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PairContraction
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.State

/-!
# Averages of states of singular forms

For forms that need not be smooth on the coordinates of a space of residual fields, the average
with the tensor of a kernel of their state is the state of the combined representatives with the
propagator shifted by the pairs of neighbours.

## Main results

* `QuantisationTheory.BVBFV.eventually_coeff_feynmanState_combined`
-/

open Function
open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}

/-- On formal functionals the tensor of a kernel contracts as the pairs of neighbours. -/
theorem iterate_scaledContraction_kernelTensor (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1)
    {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    (scaledContraction (kernelTensor ι W K))^[j] X =
      (pairContraction (G := W.gaugeData) (fun s : NeighbourPair W => K s.1.1 s.1.2)
        (fun s => s.1.1) fun s => s.1.2)^[j] X := by
  induction j with
  | zero => rw [iterate_zero_apply, iterate_zero_apply]
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    exact funext fun a => scaledContraction_kernelTensor hK (iterate_scaledContraction_mem hX j) a

/-- **The average of the state of arbitrary forms is a state.** -/
theorem eventually_coeff_feynmanState_combined {V : Interaction n P.M ι} (hV : V.IsUnimodular)
    (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    (chi0 : (r : W.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
    (chiDual0 : (r : W.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)
    (eta0 : (p : P.M × P.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    {μ : (p : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    (hμ : ∀ p : P.M × P.M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
      μ p u = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
        crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) u)
    {χ : (t : W'.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ}
    {χ' : (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ}
    (hχ : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : W.deg r = W'.deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : W'.Res) (x : P.M)
        (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : W.deg r = W'.deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0)
    (hconv : ∀ t : ℝ, FeynmanStateConverges V
      (W.gaugeData.withForms (eta0 + t • μ) chi0 chiDual0) P.orientation P.boundaryOrientation)
    (k : ℕ) (l : List (W'.gaugeData.variables ι).Point) :
    ∀ᶠ N : ℕ in Filter.atTop,
      PowerSeries.coeff k (feynmanState V (W'.gaugeData.withForms (eta0 + μ) χ χ') P.orientation
          P.boundaryOrientation l) =
        PowerSeries.coeff k (comap (substitutionMap (componentMatrix ι M))
          (contractionExp (kernelTensor ι W K) N
            (feynmanState V (W.gaugeData.withForms eta0 chi0 chiDual0) P.orientation
              P.boundaryOrientation)) l) := by
  let X : ℝ → List (W.gaugeData.variables ι).Point → StateRing := fun t =>
    feynmanState V (W.gaugeData.withForms (eta0 + t • μ) chi0 chiDual0) P.orientation
      P.boundaryOrientation
  have hconv₀ : FeynmanStateConverges V (W.gaugeData.withForms eta0 chi0 chiDual0) P.orientation
      P.boundaryOrientation := by
    have h := hconv 0
    rw [zero_smul, add_zero] at h
    exact h
  set F₀ : List (W.gaugeData.variables ι).Point → StateRing :=
    feynmanState V (W.gaugeData.withForms eta0 chi0 chiDual0) P.orientation P.boundaryOrientation
  have hF₀ : F₀ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := W.gaugeData.withForms eta0 chi0 chiDual0) W.deg_le
      hconv₀
  have hiter := fun j => iterate_scaledContraction_kernelTensor hK.deg_eq hF₀ j
  have hone : ∀ a : List (W.gaugeData.variables ι).Point, ∀ᶠ N in Filter.atTop,
      ∀ j ≤ k, PowerSeries.coeff j (X 1 a) =
        PowerSeries.coeff j (contractionExp (kernelTensor ι W K) N F₀ a) := fun a =>
    ((Set.finite_Iic k).eventually_all).2 fun j _ => by
      refine (eventually_coeff_feynmanState_withForms_add
        (G := W.gaugeData.withForms eta0 chi0 chiDual0)
        (c := fun s : NeighbourPair W => K s.1.1 s.1.2) (r := fun s => s.1.1)
        (r' := fun s => s.1.2) hV W.deg_le (fun s => s.2) hμ hconv j a).mono fun N hN => ?_
      refine Eq.trans ?_ (hN.trans ?_)
      · exact congrArg (fun η => PowerSeries.coeff j (feynmanState V
          (W.gaugeData.withForms η chi0 chiDual0) P.orientation P.boundaryOrientation a))
            (show eta0 + (1 : ℝ) • μ = eta0 + μ by rw [one_smul])
      · refine congrArg (PowerSeries.coeff j) ?_
        simp only [contractionExp, Finset.sum_apply, Pi.smul_apply, hiter]
        exact Finset.sum_congr rfl fun i _ => (algebraMap_smul StateRing _ _).symm
  have hev : ∀ᶠ N in Filter.atTop,
      ∀ a ∈ (substitutionMap (componentMatrix ι M)).choices l, ∀ j ≤ k,
        PowerSeries.coeff j (X 1 a) =
          PowerSeries.coeff j (contractionExp (kernelTensor ι W K) N F₀ a) :=
    (List.finite_toSet _).eventually_all.2 fun a _ => hone a
  refine hev.mono fun N hN => Eq.trans ?_ (AgreeUpTo.list_sum _ hN k le_rfl)
  have hconv₁ : FeynmanStateConverges V (W.gaugeData.withForms (eta0 + μ) chi0 chiDual0)
      P.orientation P.boundaryOrientation := by
    have h := hconv 1
    rw [one_smul] at h
    exact h
  refine congrArg (PowerSeries.coeff k) (Eq.trans
    (congrFun (comap_feynmanState_combined hM hχ hχ' hconv₁).symm l) ?_)
  exact congrArg (fun η => comap (substitutionMap (componentMatrix ι M))
    (feynmanState V (W.gaugeData.withForms η chi0 chiDual0) P.orientation P.boundaryOrientation) l)
      (show eta0 + μ = eta0 + (1 : ℝ) • μ by rw [one_smul])

end QuantisationTheory.BVBFV
