/-
A continuous homotopy on a compact subset of a manifold is followed by a finite chain of smooth
maps.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Smooth chains along a continuous homotopy

Let `M` be a σ-compact Hausdorff smooth manifold and `F` a normed space.

## Main results

* `Manifold.exists_contMDiff_forall_norm_sub_lt_of_continuousOn`: a map which is continuous on a
  closed subset `K` of `M` is approximated on `K`, within any `ε > 0`, by a smooth map defined on
  all of `M`.
* `Manifold.exists_forall_norm_sub_lt_of_continuousOn_Icc_prod`: a homotopy `N t`, continuous on
  `[0, 1] × K` with `K` compact, is uniformly continuous in the parameter: nearby times give maps
  which are near each other on all of `K`.
* `Manifold.exists_chain_contMDiff_of_continuousOn`: for such a homotopy there are a subdivision
  of `[0, 1]` into `m` equal steps and smooth maps `g 0, …, g m` on `M` such that `g i` is within
  `ε` of `N (i / m)` on `K`, and consecutive maps `N (i / m)` are within `ε` of each other on `K`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f` which is continuous on a closed subset `K` of a σ-compact Hausdorff smooth manifold
is approximated on `K` by smooth maps defined on the whole manifold: for every `ε > 0` there is a
smooth `g` with `‖g y - f y‖ < ε` for all `y ∈ K`.  Nothing is asked of `f` off `K`. -/
theorem exists_contMDiff_forall_norm_sub_lt_of_continuousOn {K : Set M} (hK : IsClosed K)
    {f : M → F} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ ∀ y ∈ K, ‖g y - f y‖ < ε := by
  classical
  let t : M → Set F := fun y => if y ∈ K then Metric.ball (f y) ε else univ
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y
    by_cases hy : y ∈ K
    · simpa only [t, if_pos hy] using convex_ball (f y) ε
    · simpa only [t, if_neg hy] using convex_univ
  have hloc : ∀ x : M, ∃ c : F, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro x
    by_cases hx : x ∈ K
    · refine ⟨f x, ?_⟩
      have h1 : ∀ᶠ y in 𝓝[K] x, dist (f y) (f x) < ε :=
        (hf x hx).eventually (Metric.ball_mem_nhds (f x) hε)
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with y hy
      by_cases hyK : y ∈ K
      · simpa only [t, if_pos hyK, Metric.mem_ball, dist_comm] using hy hyK
      · simp only [t, if_neg hyK, mem_univ]
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      simp only [t, if_neg (show y ∉ K from hy), mem_univ]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) I ht hloc
  refine ⟨g, g.contMDiff, fun y hy => ?_⟩
  have := hg y
  simpa only [t, if_pos hy, Metric.mem_ball, dist_eq_norm] using this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ChartedSpace H M] [NormedSpace ℝ F] in
/-- A homotopy `N t` of maps into a normed space which is continuous on `[0, 1] × K`, with `K`
compact, is uniformly continuous in the parameter: for every `ε > 0` there is `δ > 0` such that
for `t, t' ∈ [0, 1]` with `|t - t'| < δ` the maps `N t` and `N t'` are within `ε` of each other
at every point of `K`. -/
theorem exists_forall_norm_sub_lt_of_continuousOn_Icc_prod {K : Set M} (hK : IsCompact K)
    {N : ℝ → M → F} (hN : ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 1 ×ˢ K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |t - t'| < δ →
      ∀ y ∈ K, ‖N t y - N t' y‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : C(Icc (0 : ℝ) 1 × K, F) :=
    ⟨fun p => N p.1 p.2, by
      have h1 : Continuous (fun p : Icc (0 : ℝ) 1 × K => ((p.1 : ℝ), (p.2 : M))) := by fun_prop
      exact hN.comp_continuous h1 fun p => ⟨p.1.2, p.2.2⟩⟩
  have hu : UniformContinuous φ.curry :=
    CompactSpace.uniformContinuous_of_continuous φ.curry.continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ, hδ, fun t ht t' ht' htt y hy => ?_⟩
  have h2 : dist (φ.curry ⟨t, ht⟩) (φ.curry ⟨t', ht'⟩) < ε := h (by simpa [Subtype.dist_eq,
    Real.dist_eq] using htt)
  have h3 := (ContinuousMap.dist_apply_le_dist (f := φ.curry ⟨t, ht⟩) (g := φ.curry ⟨t', ht'⟩)
    ⟨y, hy⟩).trans_lt h2
  rw [dist_eq_norm] at h3
  exact h3

/-- **Chain of smooth maps along a homotopy.** Let `K` be a compact subset of a σ-compact
Hausdorff smooth manifold `M` and `N t` a homotopy of maps into a normed space, continuous on
`[0, 1] × K`.  For every `ε > 0` there are a number `m > 0` of steps and maps `g 0, g 1, …`, each
smooth on the whole of `M`, such that on `K` the map `g i` is within `ε` of `N (i / m)` for every
`i ≤ m`, and `N ((i + 1) / m)` is within `ε` of `N (i / m)` for every `i < m`.  Nothing is asked
of the homotopy off `K`. -/
theorem exists_chain_contMDiff_of_continuousOn {K : Set M} (hK : IsCompact K)
    {N : ℝ → M → F} (hN : ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 1 ×ˢ K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : ℕ → M → F), 0 < m ∧ (∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (g i)) ∧
      (∀ i ≤ m, ∀ y ∈ K, ‖g i y - N ((i : ℝ) / m) y‖ < ε) ∧
      ∀ i < m, ∀ y ∈ K, ‖N (((i + 1 : ℕ) : ℝ) / m) y - N ((i : ℝ) / m) y‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_norm_sub_lt_of_continuousOn_Icc_prod hK hN hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmem : ∀ i ≤ m, ((i : ℝ) / m) ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hmR]
    exact_mod_cast hi
  have hslice : ∀ i ≤ m, ContinuousOn (N ((i : ℝ) / m)) K := by
    intro i hi
    have h1 : ContinuousOn (fun y : M => (((i : ℝ) / m, y) : ℝ × M)) K := by fun_prop
    exact hN.comp h1 fun y hy => ⟨hmem i hi, hy⟩
  have hex : ∀ i : ℕ, ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧
      (i ≤ m → ∀ y ∈ K, ‖g y - N ((i : ℝ) / m) y‖ < ε) := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨g, hg, hgK⟩ :=
        exists_contMDiff_forall_norm_sub_lt_of_continuousOn I hK.isClosed (hslice i hi) hε
      exact ⟨g, hg, fun _ => hgK⟩
    · exact ⟨fun _ => 0, contMDiff_const, fun h => absurd h hi⟩
  choose g hg hgK using hex
  refine ⟨m, g, hm0, hg, fun i hi => hgK i hi, fun i hi y hy => ?_⟩
  refine h _ (hmem (i + 1) hi) _ (hmem i hi.le) ?_ y hy
  have h1 : (((i + 1 : ℕ) : ℝ) / m) - (i : ℝ) / m = 1 / m := by
    push_cast
    ring
  rw [h1, abs_of_pos (by positivity), one_div_lt hmR hδ]
  exact hm

end Manifold
