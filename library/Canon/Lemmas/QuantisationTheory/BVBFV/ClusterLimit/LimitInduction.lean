/-
Limits of integrals, proved stratum by stratum.
-/
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.PartitionOfUnity

/-!
# Limits of integrals, stratum by stratum

Locally integrable functions `f h` converge to `f₀` on an open set when, against every continuous
function with compact support there, their integrals converge as `h → 0`.  This property is
local.  If it holds off a closed set, it holds on a neighbourhood where the mass of `f h` near the
set is negligible: the induction by which clusters of configurations are shown to contribute
nothing.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsLimitOn μ f f₀ U`: the convergence.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsLimitOn.of_forall_nhds`: it is local.
* `QuantisationTheory.BVBFV.ClusterLimit.IsLimitOn.of_negligible`: a closed set is filled in.
* `QuantisationTheory.BVBFV.ClusterLimit.isLimitOn_of_strata`: the induction.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
  {f : ℝ → Z → ℝ} {f₀ : Z → ℝ}

/-- The integrals of `f h` against continuous functions with compact support in `U` tend to those
of `f₀` as `h → 0` from above. -/
def IsLimitOn (μ : Measure Z) (f : ℝ → Z → ℝ) (f₀ : Z → ℝ) (U : Set Z) : Prop :=
  ∀ χ : Z → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ U →
    Tendsto (fun h => ∫ z, χ z * f h z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, χ z * f₀ z ∂μ))

variable [OpensMeasurableSpace Z] [LocallyCompactSpace Z] [T2Space Z]
  (hf : ∀ᶠ h in 𝓝[>] 0, LocallyIntegrable (f h) μ) (hf₀ : LocallyIntegrable f₀ μ)

omit [LocallyCompactSpace Z] in
/-- A locally integrable function times a continuous one with compact support is integrable. -/
theorem integrable_mul_of_hasCompactSupport {χ g : Z → ℝ} (hg : LocallyIntegrable g μ)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) : Integrable (fun z => χ z * g z) μ :=
  hg.integrable_smul_left_of_hasCompactSupport hχ hc

include hf hf₀

/-- **The property is local.** -/
theorem IsLimitOn.of_forall_nhds {U : Set Z}
    (hloc : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ IsLimitOn μ f f₀ V) : IsLimitOn μ f f₀ U := by
  intro χ hχ hc hsub
  choose V hVo hzV hV using fun z : tsupport χ => hloc z (hsub z.2)
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover V hVo fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  have hcov : tsupport χ ⊆ ⋃ i : T, V i := fun z hz => by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hT hz)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨ρ, hρ, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hc
    (fun i : T => V i) (fun i => hVo i) (locallyFinite_of_finite _) hcov
  have hsum : ∀ z, χ z = ∑ i, ρ i z * χ z := fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hz, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hcont : ∀ i, Continuous fun z => ρ i z * χ z := fun i => (ρ i).continuous.mul hχ
  have hcs : ∀ i, HasCompactSupport fun z => ρ i z * χ z := fun i => hc.mul_left
  have hparts : ∀ {g : Z → ℝ}, LocallyIntegrable g μ →
      ∑ i, ∫ z, ρ i z * χ z * g z ∂μ = ∫ z, χ z * g z ∂μ := fun hg => by
    rw [← integral_finsetSum _ fun i _ => integrable_mul_of_hasCompactSupport hg (hcont i) (hcs i)]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [← Finset.sum_mul]; rw [Finset.sum_mul (f := fun i => ρ i z), ← hsum])
  rw [← hparts hf₀]
  refine (tendsto_finsetSum _ fun (i : T) _ => hV i _ (hcont i) (hcs i) ?_).congr' ?_
  · exact (tsupport_mul_subset_left).trans (hρ i)
  · filter_upwards [hf] with h hh
    exact hparts hh

omit [LocallyCompactSpace Z] in
/-- **Filling in a closed set.**  If `f h → f₀` on `U` off a closed set `S`, and there are cut-offs
equal to one near `S` against which both the `f h` and `f₀` have negligible mass, then
`f h → f₀` on `U`. -/
theorem IsLimitOn.of_negligible {U S : Set Z} (hoff : IsLimitOn μ f f₀ (U \ S))
    (hneg : ∀ χ : Z → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ U → ∀ ε, 0 < ε →
      ∃ θ : Z → ℝ, Continuous θ ∧ (∀ z ∈ S ∩ tsupport χ, θ =ᶠ[𝓝 z] fun _ => 1) ∧
        |∫ z, χ z * θ z * f₀ z ∂μ| ≤ ε ∧
        ∀ᶠ h in 𝓝[>] 0, |∫ z, χ z * θ z * f h z ∂μ| ≤ ε) : IsLimitOn μ f f₀ U := by
  intro χ hχ hc hsub
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨θ, hθ, hone, h₀, hh⟩ := hneg χ hχ hc hsub (ε / 4) (by positivity)
  have hcont : Continuous fun z => χ z * (1 - θ z) := hχ.mul (continuous_const.sub hθ)
  have hcs : HasCompactSupport fun z => χ z * (1 - θ z) := hc.mul_right
  have hsupp : tsupport (fun z => χ z * (1 - θ z)) ⊆ U \ S := fun z hz => by
    refine ⟨hsub (tsupport_mul_subset_left hz), fun hzS => ?_⟩
    have hev := hone z ⟨hzS, tsupport_mul_subset_left hz⟩
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
    filter_upwards [hev] with w hw
    simp [hw]
  have hlim := Metric.tendsto_nhds.1 (hoff _ hcont hcs hsupp) (ε / 4) (by positivity)
  have hθc : Continuous fun z => χ z * θ z := hχ.mul hθ
  have hθcs : HasCompactSupport fun z => χ z * θ z := hc.mul_right
  filter_upwards [hlim, hh, hf] with h h1 h2 hint
  have hsplit : ∀ {g : Z → ℝ}, LocallyIntegrable g μ → ∫ z, χ z * g z ∂μ =
      (∫ z, χ z * (1 - θ z) * g z ∂μ) + ∫ z, χ z * θ z * g z ∂μ := fun hg => by
    rw [← integral_add (integrable_mul_of_hasCompactSupport hg hcont hcs)
      (integrable_mul_of_hasCompactSupport hg hθc hθcs)]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [Real.dist_eq] at h1 ⊢
  rw [hsplit hint, hsplit hf₀, add_sub_add_comm]
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1.le ((abs_sub _ _).trans (add_le_add h2 h₀)))
    _ < ε := by linarith

/-- **The induction.**  If `f h → f₀` near the points of rank zero of an open set, the points of
rank at most `k` form open sets, and at every point of rank `k > 0` of the open set the points of
rank `k` are negligible in a neighbourhood, then `f h → f₀` on the open set. -/
theorem isLimitOn_of_strata {U : Set Z} (hU : IsOpen U) (rank : Z → ℕ)
    (hopen : ∀ k, IsOpen {z | rank z ≤ k}) (hzero : IsLimitOn μ f f₀ (U ∩ {z | rank z = 0}))
    (hneg : ∀ k, ∀ z ∈ U, rank z = k + 1 → ∃ V, IsOpen V ∧ z ∈ V ∧
      ∀ χ : Z → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ V → ∀ ε, 0 < ε →
        ∃ θ : Z → ℝ, Continuous θ ∧
          (∀ w ∈ {w | rank w = k + 1} ∩ tsupport χ, θ =ᶠ[𝓝 w] fun _ => 1) ∧
          |∫ z, χ z * θ z * f₀ z ∂μ| ≤ ε ∧
          ∀ᶠ h in 𝓝[>] 0, |∫ z, χ z * θ z * f h z ∂μ| ≤ ε) :
    IsLimitOn μ f f₀ U := by
  have hk : ∀ k, IsLimitOn μ f f₀ (U ∩ {z | rank z ≤ k}) := fun k => by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      refine IsLimitOn.of_forall_nhds hf hf₀ fun z ⟨hzU, (hz : rank z ≤ k + 1)⟩ => ?_
      rcases Nat.lt_or_ge (rank z) (k + 1) with hlt | hge
      · exact ⟨_, hU.inter (hopen k), ⟨hzU, Nat.lt_succ_iff.1 hlt⟩, ih⟩
      · obtain ⟨V, hVo, hzV, hV⟩ := hneg k z hzU (le_antisymm hz hge)
        refine ⟨V ∩ (U ∩ {w | rank w ≤ k + 1}), hVo.inter (hU.inter (hopen _)), ⟨hzV, hzU, hz⟩, ?_⟩
        refine IsLimitOn.of_negligible hf hf₀ (S := {w | rank w = k + 1}) ?_ fun χ hχ hc hsub =>
          hV χ hχ hc (hsub.trans inter_subset_left)
        exact fun χ hχ hc hsub => ih χ hχ hc fun w hw => by
          obtain ⟨⟨-, h0, h1⟩, h2⟩ := hsub hw
          refine ⟨h0, ?_⟩
          simp only [mem_ofPred_eq] at h1 h2 ⊢
          omega
  exact IsLimitOn.of_forall_nhds hf hf₀ fun z hz =>
    ⟨_, hU.inter (hopen _), ⟨hz, le_refl (rank z)⟩, hk _⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
