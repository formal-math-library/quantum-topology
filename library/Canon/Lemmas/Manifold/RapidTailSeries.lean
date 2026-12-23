/-
Smoothness of series of operators applied to tails of a smooth map.
-/
import Canon.Lemmas.Analysis.SeriesWithinConvex
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth series of operators on tails of a smooth map

Let `Q k` be uniformly bounded operators tending strongly to zero, such as the projections to the
tails of a Hilbert basis, and `f` a smooth map on a finite-dimensional manifold, with corners
allowed.  Along a subsequence `k j` the derivatives of `Q (k j) ∘ f` decrease faster than any bounds
given in advance for the derivatives of the operator functions `T j`, so `∑ T j t (Q (k j) (f m))`
is smooth in `(t, m)`.  This glues infinitely many shifts of coordinates into one smooth homotopy.

## Main results

* `eventually_forall_norm_compContinuousMultilinearMap_le`: the derivatives are uniformly small
  on compact sets.
* `exists_strictMono_contMDiff_tsum`: the subsequence and the smoothness of the series.
* `exists_monotone_zero_contMDiff_tsum`: the same with the subsequence starting at zero.
-/

open Filter Set
open scoped ContDiff Manifold Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Bounded operators tending strongly to zero are small on compact sets. -/
theorem eventually_forall_norm_apply_lt_of_tendsto {Q : ℕ → F →L[ℝ] G} {B : ℝ}
    (hB : ∀ k, ‖Q k‖ ≤ B) (hQ : ∀ x, Tendsto (fun k => Q k x) atTop (𝓝 0)) {S : Set F}
    (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ x ∈ S, ‖Q k x‖ < ε := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨t, -, htf, hcover⟩ := hS.finite_cover_balls hδ
  have hev : ∀ᶠ k in atTop, ∀ x ∈ t, ‖Q k x‖ < ε / 2 := (eventually_all_finite htf).2 fun x _ =>
    (hQ x).norm.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hev] with k hk x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  calc ‖Q k x‖ = ‖Q k (x - y) + Q k y‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖Q k (x - y)‖ + ‖Q k y‖ := norm_add_le _ _
    _ ≤ B * (ε / (2 * (B + 1))) + ‖Q k y‖ := by
        gcongr
        exact (Q k).le_of_opNorm_le (hB k) (x - y) |>.trans (by gcongr)
    _ < ε := by linarith [hk y hy]

/-- Bounded operators tending strongly to zero, composed with a continuous family of multilinear
maps on a finite-dimensional space, are small in norm on compact sets. -/
theorem eventually_forall_norm_compContinuousMultilinearMap_le [FiniteDimensional ℝ E]
    {Q : ℕ → F →L[ℝ] G} {B : ℝ} (hB : ∀ k, ‖Q k‖ ≤ B)
    (hQ : ∀ x, Tendsto (fun k => Q k x) atTop (𝓝 0)) {n : ℕ} {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {D : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F}
    (hD : ContinuousOn D K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y ∈ K, ‖(Q k).compContinuousMultilinearMap (D y)‖ ≤ ε := by
  have hS : IsCompact ((fun p : X × (Fin n → E) => D p.1 p.2) '' (K ×ˢ Metric.closedBall 0 1)) :=
    (hK.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((hD.comp continuousOn_fst fun p hp => hp.1).eval continuousOn_snd)
  filter_upwards [eventually_forall_norm_apply_lt_of_tendsto hB hQ hS hε] with k hk y hy
  refine ContinuousMultilinearMap.opNorm_le_bound hε.le fun v => ?_
  rcases em (∃ i, v i = 0) with ⟨i, hi⟩ | hv
  · rw [ContinuousMultilinearMap.map_coord_zero _ i hi, norm_zero]
    positivity
  push Not at hv
  let w : Fin n → E := fun i => ‖v i‖⁻¹ • v i
  have hw : w ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [w, norm_smul, norm_ne_zero_iff.2 (hv i)]
  have hvw : v = fun i => ‖v i‖ • w i := by
    funext i
    simp [w, smul_smul, norm_ne_zero_iff.2 (hv i)]
  have h := (hk _ ⟨(y, w), ⟨hy, hw⟩, rfl⟩).le
  calc ‖(Q k).compContinuousMultilinearMap (D y) v‖
      = (∏ i, ‖v i‖) * ‖Q k (D y w)‖ := by
        conv_lhs => rw [hvw]
        rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_of_nonneg (by positivity)]
        rfl
    _ ≤ ε * ∏ i, ‖v i‖ := by rw [mul_comm]; gcongr

variable [CompleteSpace G]

/-- The series of operator functions on the tails of a smooth map is smooth on a line times a
compact convex set, if the derivatives of the tails decrease fast enough. -/
theorem contDiffOn_tsum_apply_tail [FiniteDimensional ℝ E] {Q : ℕ → F →L[ℝ] F} {g : E → F}
    {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    (hg : ContDiffOn ℝ ∞ g K) {T : ℕ → ℝ → F →L[ℝ] G} {C : ℕ → ℕ → ℝ}
    (hT : ∀ j, ContDiff ℝ ∞ (T j)) (hC : ∀ i j t, ‖iteratedFDeriv ℝ i (T j) t‖ ≤ C i j) {N : ℕ}
    (hsmall : ∀ l j, N ≤ j → l ≤ j → ∀ y ∈ K,
      ‖(Q j).compContinuousMultilinearMap (iteratedFDerivWithin ℝ l g K y)‖ *
        (1 + ∑ i ∈ Finset.range (j + 1), |C i j|) ≤ (1 / 2) ^ j) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => ∑' j, T j p.1 (Q j (g p.2))) (univ ×ˢ K) ∧
      ∀ t, ∀ y ∈ K, Summable fun j => T j t (Q j (g y)) := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hKu
  have hle : ∀ n : ℕ, (n : ℕ∞ω) ≤ ∞ := fun n => mod_cast le_top
  choose a ha using fun l j => hKc.exists_bound_of_continuousOn
    (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin l => E) F F
      (Q j)).continuous.comp_continuousOn (hg.continuousOn_iteratedFDerivWithin (hle l) hKu)))
  let b : ℕ → ℕ → ℝ := fun l j =>
    if N ≤ j ∧ l ≤ j then (1 / 2) ^ j / (1 + ∑ i ∈ Finset.range (j + 1), |C i j|) else |a l j|
  let v : ℕ → ℕ → ℝ := fun n j =>
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |C i j| * b (n - i) j
  have hb : ∀ l j, ∀ y ∈ K,
      ‖(Q j).compContinuousMultilinearMap (iteratedFDerivWithin ℝ l g K y)‖ ≤ b l j := by
    intro l j y hy
    by_cases h : N ≤ j ∧ l ≤ j
    · simp only [b, if_pos h]
      rw [le_div_iff₀ (by positivity)]
      exact hsmall l j h.1 h.2 y hy
    · simp only [b, if_neg h]
      exact (ha l j y hy).trans (le_abs_self _)
  have hb0 : ∀ l j, 0 ≤ b l j := fun l j => by simp only [b]; split <;> positivity
  have hv : ∀ n, Summable (v n) := by
    intro n
    refine Summable.of_norm_bounded_eventually_nat (g := fun j => 2 ^ n * (1 / 2 : ℝ) ^ j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) ?_
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop n] with j hjN hjn
    have hv0 : 0 ≤ v n j := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hb0 _ _)
    rw [Real.norm_of_nonneg hv0]
    have hkey : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |C i j| * b (n - i) j ≤
        (n.choose i : ℝ) * (1 / 2) ^ j := by
      intro i hi
      have hi' : i ∈ Finset.range (j + 1) := by simp only [Finset.mem_range] at hi ⊢; omega
      have hC' : |C i j| ≤ 1 + ∑ i ∈ Finset.range (j + 1), |C i j| :=
        (Finset.single_le_sum (fun i _ => abs_nonneg (C i j)) hi').trans (by linarith)
      rw [mul_assoc]
      gcongr
      simp only [b, if_pos (show N ≤ j ∧ n - i ≤ j from ⟨hjN, by omega⟩)]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      rw [mul_comm]
      gcongr
    refine (Finset.sum_le_sum hkey).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose n
  have hfun : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × E => T j p.1) (univ ×ˢ K) := fun j =>
    ((hT j).comp contDiff_fst).contDiffOn
  have hQg : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × E => Q j (g p.2)) (univ ×ˢ K) := fun j =>
    ((Q j).contDiff.comp_contDiffOn (hg.comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hterm : ∀ n j, ∀ p ∈ (univ : Set ℝ) ×ˢ K,
      ‖iteratedFDerivWithin ℝ n (fun p : ℝ × E => T j p.1 (Q j (g p.2))) (univ ×ˢ K) p‖ ≤
        v n j := by
    intro n j p hp
    refine (norm_iteratedFDerivWithin_clm_apply (hfun j) (hQg j) hS hp (hle n)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    have h₁ : ‖iteratedFDerivWithin ℝ i (fun p : ℝ × E => T j p.1) (univ ×ˢ K) p‖ ≤ |C i j| := by
      rw [show (fun p : ℝ × E => T j p.1) = T j ∘ ContinuousLinearMap.fst ℝ ℝ E from rfl,
        iteratedFDerivWithin_eq_iteratedFDeriv hS
          (((hT j).comp (ContinuousLinearMap.fst ℝ ℝ E).contDiff).contDiffAt.of_le (hle i)) hp,
        ContinuousLinearMap.iteratedFDeriv_comp_right _ (hT j) _ (hle i)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _)).trans ?_
      exact (hC i j _).trans (le_abs_self _)
    have h₂ : ‖iteratedFDerivWithin ℝ (n - i) (fun p : ℝ × E => Q j (g p.2)) (univ ×ˢ K) p‖ ≤
        b (n - i) j := by
      have hpre : (ContinuousLinearMap.snd ℝ ℝ E) ⁻¹' K = (univ : Set ℝ) ×ˢ K := by
        ext q; simp
      rw [show (fun p : ℝ × E => Q j (g p.2)) =
          (Q j ∘ g) ∘ ContinuousLinearMap.snd ℝ ℝ E from rfl, ← hpre,
        ContinuousLinearMap.iteratedFDerivWithin_comp_right _ ((Q j).contDiff.comp_contDiffOn hg)
          hKu (hpre ▸ hS) hp.2 (hle _),
        show ContinuousLinearMap.snd ℝ ℝ E p = p.2 from rfl,
        (Q j).iteratedFDerivWithin_comp_left (hg _ hp.2) hKu hp.2 (hle _)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
      exact hb _ j _ hp.2
    gcongr
  refine ⟨contDiffOn_tsum_of_convex (convex_univ.prod hK) hS
    (fun j => (hfun j).clm_apply (hQg j)) hv hterm, fun t y hy => ?_⟩
  refine Summable.of_norm_bounded (hv 0) fun j => ?_
  simpa [norm_iteratedFDerivWithin_zero] using hterm 0 j (t, y) ⟨mem_univ _, hy⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [SigmaCompactSpace M]

/-- For a smooth map into a normed space, bounded operators `Q k` tending strongly to zero and
prescribed bounds on the derivatives, some subsequence makes every series of operator functions
with these bounds, applied to the tails, smooth on the line times the manifold. -/
theorem exists_strictMono_contMDiff_tsum {f : M → F} (hf : ContMDiff IM 𝓘(ℝ, F) ∞ f)
    {Q : ℕ → F →L[ℝ] F} {B : ℝ} (hB : ∀ k, ‖Q k‖ ≤ B)
    (hQ : ∀ x, Tendsto (fun k => Q k x) atTop (𝓝 0)) (C : ℕ → ℕ → ℝ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ T : ℕ → ℝ → F →L[ℝ] G, (∀ j, ContDiff ℝ ∞ (T j)) →
      (∀ i j t, ‖iteratedFDeriv ℝ i (T j) t‖ ≤ C i j) →
      ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, G) ∞
          (fun p : ℝ × M => ∑' j, T j p.1 (Q (k j) (f p.2))) ∧
        ∀ t m, Summable fun j => T j t (Q (k j) (f m)) := by
  classical
  have hball : ∀ x : M, ∃ r > 0, Metric.closedBall (extChartAt IM x x) r ∩ range IM ⊆
      (extChartAt IM x).target := by
    intro x
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := IM) x)
    exact ⟨r / 2, half_pos hr, fun y hy =>
      hsub ⟨Metric.closedBall_subset_ball (half_lt_self hr) hy.1, hy.2⟩⟩
  choose r hr hsub using hball
  let K : M → Set EM := fun x => Metric.closedBall (extChartAt IM x x) (r x) ∩ range IM
  let U : M → Set M := fun x =>
    (chartAt HM x).source ∩ extChartAt IM x ⁻¹' Metric.ball (extChartAt IM x x) (r x)
  have hUo : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_preimage x Metric.isOpen_ball
  have hU : ∀ x, U x ∈ 𝓝 x := fun x =>
    (hUo x).mem_nhds ⟨mem_chart_source HM x, Metric.mem_ball_self (hr x)⟩
  have hKc : ∀ x, IsCompact (K x) := fun x =>
    (isCompact_closedBall _ _).inter_right IM.isClosed_range
  have hKv : ∀ x, Convex ℝ (K x) := fun x => (convex_closedBall _ _).inter IM.convex_range
  have hKu : ∀ x, UniqueDiffOn ℝ (K x) := fun x => by
    refine uniqueDiffOn_convex (hKv x) ?_
    have hc : extChartAt IM x x ∈ closure (interior (range IM)) :=
      IM.range_subset_closure_interior ((extChartAt_target_subset_range x)
        (mem_extChartAt_target x))
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hc _ Metric.isOpen_ball
      (Metric.mem_ball_self (hr x))
    refine ⟨z, ?_⟩
    rw [interior_inter]
    exact ⟨interior_mono Metric.ball_subset_closedBall
      (by rwa [Metric.isOpen_ball.interior_eq]), hz'⟩
  let g : M → EM → F := fun x => f ∘ (extChartAt IM x).symm
  have hg : ∀ x, ContDiffOn ℝ ∞ (g x) (K x) := fun x =>
    (contMDiffOn_iff_contDiffOn.1
      ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)))).mono (hsub x)
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact hU
  obtain ⟨enc, henc⟩ := hs.exists_injective_nat
  have hev : ∀ j, ∀ᶠ k in atTop, ∀ x : s, enc x ≤ j → ∀ l ≤ j, ∀ y ∈ K x,
      ‖(Q k).compContinuousMultilinearMap (iteratedFDerivWithin ℝ l (g x) (K x) y)‖ *
        (1 + ∑ i ∈ Finset.range (j + 1), |C i j|) ≤ (1 / 2) ^ j := by
    intro j
    refine (eventually_all_finite (I := {x : s | enc x ≤ j})
      ((finite_le_nat j).preimage henc.injOn)).2 fun x _ => ?_
    refine (eventually_all_finite (finite_le_nat j)).2 fun l _ => ?_
    filter_upwards [eventually_forall_norm_compContinuousMultilinearMap_le hB hQ (hKc x)
      ((hg x).continuousOn_iteratedFDerivWithin (m := l) (mod_cast le_top) (hKu x))
      (show 0 < (1 / 2 : ℝ) ^ j / (1 + ∑ i ∈ Finset.range (j + 1), |C i j|) by positivity)]
      with k hk y hy
    exact (le_div_iff₀ (by positivity)).1 (hk y hy)
  obtain ⟨k, hk, hkj⟩ := extraction_forall_of_eventually hev
  refine ⟨k, hk, fun T hT hC => ?_⟩
  have hloc : ∀ x : s,
      ContDiffOn ℝ ∞ (fun p : ℝ × EM => ∑' j, T j p.1 (Q (k j) (g x p.2))) (univ ×ˢ K x) ∧
        ∀ t, ∀ y ∈ K x, Summable fun j => T j t (Q (k j) (g x y)) := fun x =>
    contDiffOn_tsum_apply_tail (hKc x) (hKv x) (hKu x) (hg x) hT hC (N := enc x)
      fun l j hj hl y hy => hkj j x hj l hl y hy
  have hmem : ∀ (x : M), ∀ q ∈ U x, extChartAt IM x q ∈ K x ∧
      (extChartAt IM x).symm (extChartAt IM x q) = q := by
    rintro x q ⟨hq, hqb⟩
    have hq' : q ∈ (extChartAt IM x).source := by rwa [extChartAt_source]
    exact ⟨⟨Metric.ball_subset_closedBall hqb,
      extChartAt_target_subset_range x ((extChartAt IM x).map_source hq')⟩,
      (extChartAt IM x).left_inv hq'⟩
  have hcover : ∀ q : M, ∃ x : s, q ∈ U x := fun q => by
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ q : q ∈ ⋃ x ∈ s, U x)
    exact ⟨⟨x, hx⟩, hqx⟩
  refine ⟨fun p => ?_, fun t q => ?_⟩
  · obtain ⟨x, hx⟩ := hcover p.2
    have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, ℝ × EM) ∞
        (fun p : ℝ × M => (p.1, extChartAt IM (x : M) p.2)) (univ ×ˢ U x) :=
      contMDiffOn_fst.prodMk_space
        (contMDiffOn_extChartAt.comp contMDiffOn_snd fun p hp => hp.2.1)
    have h := (contMDiffOn_iff_contDiffOn.2 (hloc x).1).comp hφ
      fun p hp => ⟨mem_univ _, (hmem x p.2 hp.2).1⟩
    refine (h.congr fun p hp => ?_).contMDiffAt
      ((isOpen_univ.prod (hUo x)).mem_nhds ⟨mem_univ _, hx⟩)
    simp only [Function.comp_apply, g, (hmem x p.2 hp.2).2]
  · obtain ⟨x, hx⟩ := hcover q
    have h := (hloc x).2 t _ (hmem x q hx).1
    simpa only [g, Function.comp_apply, (hmem x q hx).2] using h

/-- The subsequence may start at zero, for a series whose first term is not a tail. -/
theorem exists_monotone_zero_contMDiff_tsum {f : M → F} (hf : ContMDiff IM 𝓘(ℝ, F) ∞ f)
    {Q : ℕ → F →L[ℝ] F} {B : ℝ} (hB : ∀ k, ‖Q k‖ ≤ B)
    (hQ : ∀ x, Tendsto (fun k => Q k x) atTop (𝓝 0)) (C : ℕ → ℕ → ℝ) :
    ∃ k : ℕ → ℕ, Monotone k ∧ k 0 = 0 ∧ Tendsto k atTop atTop ∧
      ∀ T : ℕ → ℝ → F →L[ℝ] G, (∀ j, ContDiff ℝ ∞ (T j)) →
        (∀ i j t, ‖iteratedFDeriv ℝ i (T j) t‖ ≤ C i j) →
        ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, G) ∞
            (fun p : ℝ × M => ∑' j, T j p.1 (Q (k j) (f p.2))) ∧
          ∀ t m, Summable fun j => T j t (Q (k j) (f m)) := by
  obtain ⟨k, hk, h⟩ := exists_strictMono_contMDiff_tsum (G := G) hf hB hQ fun i j => C i (j + 1)
  refine ⟨fun j => j.casesOn 0 k,
    monotone_nat_of_le_succ fun j => ?_, rfl,
    (tendsto_add_atTop_iff_nat 1).1 hk.tendsto_atTop, fun T hT hC => ?_⟩
  · cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact hk.monotone j.le_succ
  · obtain ⟨hsmooth, hsum⟩ := h (fun j => T (j + 1)) (fun j => hT _) fun i j t => hC i _ t
    have hsum' : ∀ t m, Summable fun j => T j t (Q (j.casesOn 0 k) (f m)) := fun t m =>
      (summable_nat_add_iff 1).1 (hsum t m)
    refine ⟨?_, hsum'⟩
    rw [funext fun p : ℝ × M => (hsum' p.1 p.2).tsum_eq_zero_add]
    have h₀ : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, G) ∞ fun p : ℝ × M => T 0 p.1 (Q 0 (f p.2)) :=
      ((hT 0).contMDiff.comp contMDiff_fst).clm_apply
        (((Q 0).contMDiff.comp hf).comp contMDiff_snd)
    exact ((contDiff_fst.add contDiff_snd).contMDiff).comp (h₀.prodMk_space hsmooth)
