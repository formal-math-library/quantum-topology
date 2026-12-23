import Canon.Lemmas.Analysis.SeriesWithinConvex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Series of smooth maps with small weights

Countably many smooth maps from a manifold with corners to a Banach space have a smooth sum when
they are multiplied by small positive weights.

## Main results

* `Manifold.exists_convex_piece`: a convex compact neighbourhood of a point in its chart.
* `Manifold.exists_pos_contMDiff_tsum`: the weights.
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (I) in
/-- A point has a neighbourhood that its chart maps to a convex compact set in the range. -/
theorem exists_convex_piece (x : M) : ∃ (K : Set E) (U : Set M), IsCompact K ∧ Convex ℝ K ∧
    UniqueDiffOn ℝ K ∧ K ⊆ (extChartAt I x).target ∧ IsOpen U ∧ x ∈ U ∧
      U ⊆ (extChartAt I x).source ∧ MapsTo (extChartAt I x) U K := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  have h2 : 0 < r / 2 := half_pos hr
  have hv : Convex ℝ (Metric.closedBall (extChartAt I x x) (r / 2) ∩ range I) :=
    (convex_closedBall _ _).inter I.convex_range
  refine ⟨Metric.closedBall (extChartAt I x x) (r / 2) ∩ range I,
    (chartAt H x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) (r / 2),
    (isCompact_closedBall _ _).inter_right I.isClosed_range, hv, uniqueDiffOn_convex hv ?_,
    fun y hy ↦ hsub ⟨Metric.closedBall_subset_ball (half_lt_self hr) hy.1, hy.2⟩,
    isOpen_extChartAt_preimage x Metric.isOpen_ball,
    ⟨mem_chart_source H x, Metric.mem_ball_self h2⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hc : extChartAt I x x ∈ closure (interior (range I)) :=
      I.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x))
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hc _ Metric.isOpen_ball (Metric.mem_ball_self h2)
    refine ⟨z, ?_⟩
    rw [interior_inter]
    exact ⟨interior_mono Metric.ball_subset_closedBall (by rwa [Metric.isOpen_ball.interior_eq]),
      hz'⟩
  · rw [extChartAt_source]
    exact hy.1
  · exact ⟨Metric.ball_subset_closedBall hy.2, extChartAt_target_subset_range x
      ((extChartAt I x).map_source (by rw [extChartAt_source]; exact hy.1))⟩

variable [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace G]

/-- **Countably many smooth maps have a smooth sum** when they are multiplied by small weights. -/
theorem exists_pos_contMDiff_tsum {f : ℕ → M → G} (hf : ∀ k, ContMDiff I 𝓘(ℝ, G) ∞ (f k)) :
    ∃ w : ℕ → ℝ, (∀ k, 0 < w k) ∧ ContMDiff I 𝓘(ℝ, G) ∞ (fun x ↦ ∑' k, w k • f k x) ∧
      ∀ x, Summable fun k ↦ w k • f k x := by
  choose K U hKc hKv hKu hKt hUo hxU hUs hUK using exists_convex_piece (M := M) I
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact fun x ↦ (hUo x).mem_nhds (hxU x)
  obtain ⟨c, hc⟩ := hs.exists_injective_nat
  have hg : ∀ x k, ContDiffOn ℝ ∞ (f k ∘ (extChartAt I x).symm) (K x) := fun x k ↦
    (contMDiffOn_iff_contDiffOn.1 ((hf k).comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).mono
      (hKt x)
  choose C hC using fun x k l ↦ (hKc x).exists_bound_of_continuousOn
    ((hg x k).continuousOn_iteratedFDerivWithin (m := l) (mod_cast le_top) (hKu x))
  have hB : ∀ k, ∃ B, ∀ x : s, c x ≤ k → ∀ l ≤ k, C x k l ≤ B := fun k ↦
    (((eventually_all_finite (I := {x : s | c x ≤ k}) ((finite_le_nat k).preimage hc.injOn)).2
      fun x _ ↦ (eventually_all_finite (finite_le_nat k)).2 fun l _ ↦
        eventually_ge_atTop (C x k l))).exists
  choose B hB using hB
  let w : ℕ → ℝ := fun k ↦ (1 / 2) ^ k / (1 + |B k|)
  have hw : ∀ k, 0 < w k := fun k ↦ by positivity
  have hloc : ∀ x : s, ContDiffOn ℝ ∞
      (fun y ↦ ∑' k, w k • f k ((extChartAt I (x : M)).symm y)) (K x) ∧
        ∀ y ∈ K x, Summable fun k ↦ w k • f k ((extChartAt I (x : M)).symm y) := fun x ↦ by
    let v : ℕ → ℕ → ℝ := fun l k ↦ if c x ≤ k ∧ l ≤ k then (1 / 2) ^ k else w k * C x k l
    have hb : ∀ l k, ∀ y ∈ K x, ‖iteratedFDerivWithin ℝ l
        (w k • (f k ∘ (extChartAt I (x : M)).symm)) (K x) y‖ ≤ v l k := fun l k y hy ↦ by
      rw [iteratedFDerivWithin_const_smul_apply ((hg x k y hy).of_le (mod_cast le_top)) (hKu x) hy,
        norm_smul, Real.norm_of_nonneg (hw k).le]
      have h1 := mul_le_mul_of_nonneg_left (hC x k l y hy) (hw k).le
      by_cases h : c x ≤ k ∧ l ≤ k
      · simp only [v, if_pos h]
        refine h1.trans ((mul_le_mul_of_nonneg_left ((hB k x h.1 l h.2).trans
          ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))) (hw k).le).trans_eq ?_)
        exact div_mul_cancel₀ _ (by positivity)
      · simpa only [v, if_neg h] using h1
    have hv : ∀ l, Summable (v l) := fun l ↦ by
      refine Summable.of_norm_bounded_eventually_nat (g := fun k ↦ (1 / 2 : ℝ) ^ k)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
      filter_upwards [eventually_ge_atTop (c x), eventually_ge_atTop l] with k hk hl
      simp [v, hk, hl]
    refine ⟨contDiffOn_tsum_of_convex (hKv x) (hKu x) (fun k ↦ (hg x k).const_smul (w k)) hv hb,
      fun y hy ↦ .of_norm_bounded (hv 0) fun k ↦ ?_⟩
    simpa using hb 0 k y hy
  have hcover : ∀ q : M, ∃ x : s, q ∈ U x := fun q ↦ by
    obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ q : q ∈ ⋃ x ∈ s, U x)
    exact ⟨⟨x, hx⟩, hq⟩
  refine ⟨w, hw, fun q ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hcover q
    have h := (contMDiffOn_iff_contDiffOn.2 (hloc x).1).comp
      ((contMDiffOn_extChartAt (x := (x : M))).mono fun y hy ↦ ?_) (hUK x)
    · refine (h.congr fun y hy ↦ ?_).contMDiffAt ((hUo x).mem_nhds hx)
      simp only [Function.comp_apply, (extChartAt I (x : M)).left_inv (hUs x hy)]
    · rw [← extChartAt_source I]
      exact hUs x hy
  · obtain ⟨x, hx⟩ := hcover q
    simpa only [(extChartAt I (x : M)).left_inv (hUs x hx)] using (hloc x).2 _ (hUK x hx)

end Manifold
