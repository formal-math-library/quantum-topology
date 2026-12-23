/-
The differential of a propagator as a current.
-/
import Canon.Lemmas.Supplements.BVBFV.BulkPairFace
import Canon.Lemmas.Supplements.BVBFV.BulkPairIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Cutoff

/-!
# The differential of a propagator as a current

The differential of a propagator cut off near the diagonal tends to the differential off the
diagonal plus the current of the diagonal.

## Main results

* `Supplements.tendsto_pairing_extDeriv_cutoffForm`
-/

open scoped Manifold ContDiff Topology
open BVBFV Manifold Manifold.LocalCohomology Set Filter
open QuantisationTheory.BVBFV (cutoffForm differentiatedTerm eventually_pairCutoff_eq_zero
  isSmoothForm_cutoffForm pairCutoff tendsto_integral_cutoffFactor)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {P : PolarisedManifold n} {A : Type} [Fintype A] {e : A → P.M → ℝ} {q p : ℕ}

/-- The pull-back of a cut-off form is zero where that of the form is, if the points differ. -/
theorem pullback_cutoffForm_eq_zero {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (he : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (e a)) (ε : ℝ) {q : ℕ} {η : P.PairForm q}
    {f : X → P.M × P.M} {x : X} (h : (f x).1 ≠ (f x).2 →
      pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η x = 0) :
    pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f (cutoffForm e ε η) x = 0 := by
  have hs : pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f (cutoffForm e ε η) x =
      pairCutoff e ε (f x) • pullback I ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η x := rfl
  rw [hs]
  by_cases hx : (f x).1 = (f x).2
  · rw [(eventually_pairCutoff_eq_zero e he ε (f x) hx).self_of_nhds, zero_smul]
  · rw [h hx, smul_zero]

variable {u : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
  {v : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}

/-- **The differential of a propagator cut off near the diagonal** tends to that off the diagonal
plus the current of the diagonal. -/
theorem tendsto_pairing_extDeriv_cutoffForm {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}
    (h : IsPropagator P repA repB η) (he : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
    (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x') {χ : P.PairForm (n + 1)}
    (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hd : ∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = χ z)
    (hu : IsSmoothForm (𝓡∂ (n + 1)) u) (hv : IsSmoothForm (𝓡∂ (n + 1)) v) (hqp : q + p = n + 1) :
    Tendsto (fun ε => pairing (P.orientation.prod P.orientation)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (cutoffForm e ε η)) (externalWedge u v))
      (𝓝[>] 0) (𝓝 (pairing (P.orientation.prod P.orientation) χ (externalWedge u v) +
        P.wedgeIntegral u v)) := by
  set G := edgeData P η
  have hS : ∀ j ∈ edgeFactors η u v, j.IsRegular := by
    simp only [edgeFactors, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by simp, h.1⟩, hu, hv⟩
  have hdeg : ((edgeFactors η u v).map PointFactor.degree).sum + 1 = 2 * (n + 1) + 0 * n := by
    simp [edgeFactors, PointFactor.degree]
    omega
  have hlim := tendsto_integral_cutoffFactor e he hinj (k := 2) (m := 0) (G := G)
    (S := edgeFactors η u v) (i := ⟨0, by simp [edgeFactors]⟩) (lam := η) (fun _ => Nat.zero_le _)
    rfl h.1 hS hdeg (fun j _ b => b.elim0) rfl
  rw [sum_stratumFace_edgeFactors h hu hv hqp, sub_neg_eq_add] at hlim
  have h1 : configurationIntegral P.orientation P.boundaryOrientation
      (differentiatedTerm G (edgeFactors η u v) ⟨0, by simp [edgeFactors]⟩) =
      (pairing (P.orientation.prod P.orientation) χ (externalWedge u v) : ℂ) := by
    rw [← configurationIntegral_edgeFactors hχ hu hv G]
    refine (configurationIntegral_congr fun x y hx hy hxi w => ?_).2
    have hne : x 0 ≠ x 1 := fun h => absurd (hx h) (by simp)
    have hdx := hd (x 0, x 1) hne
    simp only [differentiatedTerm, edgeFactors, List.take_zero, List.map_nil, List.sum_nil,
      pow_zero, one_mul, List.set_cons_zero, List.get_eq_getElem, List.getElem_cons_zero]
    refine congrArg (fun T => ((wedgeValue ((⟨n + 1, T⟩ : HomForm (ConfigurationVector n 2 0)) ::
      valueList G [.point (Sum.inl 0) q u, .point (Sum.inl 1) p v] x y) w : ℝ) : ℂ)) ?_
    exact congrArg (fun T : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin (n + 1)]→L[ℝ] ℝ => T.compContinuousLinearMap _) hdx
  rw [h1] at hlim
  have h2 := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Complex.add_re, Complex.ofReal_re] at h2
  refine h2.congr fun ε => ?_
  rw [← Complex.ofReal_re (pairing _ _ _), ← configurationIntegral_edgeFactors
    (isSmoothForm_cutoffForm e he ε h.1).extDeriv hu hv G]
  simp only [edgeFactors, Function.comp_apply, List.take_zero, List.map_nil, List.sum_nil, pow_zero,
    one_mul, List.set_cons_zero]

end Supplements
