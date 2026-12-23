/-
Gluing two functions that are smooth near closed sets.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing functions along closed sets

Two functions on a manifold are given, each smooth near a closed set. If they agree near the common
points of the closed sets, there is one smooth function that agrees with each of them near its set.

## Main result

* `Manifold.exists_contMDiff_eventuallyEq_of_inter`: the function.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two functions that are smooth near closed sets, and agree near their common points, agree near
these sets with one smooth function. -/
theorem exists_contMDiff_eventuallyEq_of_inter {s t : Set M} (hs : IsClosed s) (ht : IsClosed t)
    {f g : M → V} (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ f y)
    (hg : ∀ x ∈ t, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ g y)
    (h : ∀ x ∈ s, x ∈ t → f =ᶠ[𝓝 x] g) : ∃ k : M → V, ContMDiff I 𝓘(ℝ, V) ∞ k ∧
      (∀ x ∈ s, k =ᶠ[𝓝 x] f) ∧ ∀ x ∈ t, k =ᶠ[𝓝 x] g := by
  classical
  have hV : IsOpen {x | f =ᶠ[𝓝 x] g} := isOpen_setOfPred_eventually_nhds
  -- a function which need not be smooth elsewhere
  obtain ⟨U, hU, hsU, hUt⟩ := normal_exists_closure_subset (hs.sdiff hV)
    (ht.sdiff hV).isOpen_compl fun x hx hxt => hx.2 (h x hx.1 hxt.1)
  set k : M → V := U.piecewise f g with hk
  have hks (x : M) (hx : x ∈ s) : k =ᶠ[𝓝 x] f := by
    by_cases hxV : f =ᶠ[𝓝 x] g
    · filter_upwards [hxV] with y hy
      by_cases hyU : y ∈ U <;> simp [hk, hyU, hy]
    · filter_upwards [hU.mem_nhds (hsU ⟨hx, hxV⟩)] with y hy
      simp [hk, hy]
  have hkt (x : M) (hx : x ∈ t) : k =ᶠ[𝓝 x] g := by
    by_cases hxV : f =ᶠ[𝓝 x] g
    · filter_upwards [hxV] with y hy
      by_cases hyU : y ∈ U <;> simp [hk, hyU, hy]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun hxU => hUt hxU ⟨hx, hxV⟩] with y hy
      exact piecewise_eq_of_notMem _ _ _ fun hyU => hy (subset_closure hyU)
  have hW : IsOpen {x | ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ k y} :=
    isOpen_setOfPred_eventually_nhds
  have hstW : s ∪ t ⊆ {x | ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ k y} := by
    rintro x (hx | hx)
    · filter_upwards [hf x hx, (hks x hx).eventuallyEq_nhds] with y hy hy'
      exact hy.congr_of_eventuallyEq hy'
    · filter_upwards [hg x hx, (hkt x hx).eventuallyEq_nhds] with y hy hy'
      exact hy.congr_of_eventuallyEq hy'
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hW.isClosed_compl
    (hs.union ht) (disjoint_compl_left_iff_subset.2 hstW) (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at h0 h1
  have h2 (x : M) (hx : x ∈ s ∪ t) : (fun y => χ y • k y) =ᶠ[𝓝 x] k := by
    filter_upwards [h1 x hx] with y hy
    rw [hy, one_smul]
  refine ⟨fun y => χ y • k y, fun x => ?_, fun x hx => (h2 x (.inl hx)).trans (hks x hx),
    fun x hx => (h2 x (.inr hx)).trans (hkt x hx)⟩
  by_cases hx : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ k y
  · exact (χ.contMDiff x).smul hx.self_of_nhds
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [h0 x hx] with y hy
    rw [hy, zero_smul]

end Manifold
