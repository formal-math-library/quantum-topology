/-
Weighted series of smooth maps with supports in one compact set.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Series of smooth maps with supports in one compact set

Countably many smooth maps which vanish outside one compact set can be multiplied by positive
weights so that every absolutely summable combination of them is smooth, with values and
derivatives along a frame bounded by the sum of the absolute values of the coefficients.  This
makes the absolutely summable sequences a Banach space of smooth maps.

## Main results

* `Manifold.exists_weights_tsum`: the weights.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A smooth map cut off inside the target of a chart is smooth and bounded to every order in the
coordinates. -/
theorem contDiff_bump_smul_chart {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {x₀ : M} (hsub : tsupport χ ⊆ (extChartAt I x₀).target)
    (hopen : IsOpen (extChartAt I x₀).target) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContDiff ℝ ∞ (fun z => χ z • f ((extChartAt I x₀).symm z)) ∧ ∀ k : ℕ, ∃ C, ∀ z,
      ‖iteratedFDeriv ℝ k (fun z => χ z • f ((extChartAt I x₀).symm z)) z‖ ≤ C := by
  have hg : ContDiff ℝ ∞ (fun z => χ z • f ((extChartAt I x₀).symm z)) := by
    refine contMDiff_iff_contDiff.1 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact (hχ.contMDiff z).smul (ContMDiffAt.comp z (hf _)
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt (hopen.mem_nhds (hsub hz))))
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ : E => (0 : V)) ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  exact ⟨hg, fun k => ((hχc.smul_right (f' := fun z => f ((extChartAt I x₀).symm z))).iteratedFDeriv
    k).exists_bound_of_continuous (hg.continuous_iteratedFDeriv (mod_cast le_top))⟩

omit [FiniteDimensional ℝ E] in
/-- Combinations with weights which dominate every order are smooth, with bounded values and
derivatives. -/
theorem contDiff_tsum_weighted {g : ℕ → E → V} [CompleteSpace V]
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {w : ℕ → ℝ} {B : ℕ → ℝ}
    (hB : ∀ k i z, |w i| * ‖iteratedFDeriv ℝ k (g i) z‖ ≤ B k) {a : ℕ → ℝ}
    (ha : Summable fun i => |a i|) :
    ContDiff ℝ ∞ (fun z => ∑' i, (a i * w i) • g i z) ∧
      (∀ z, Summable fun i => (a i * w i) • g i z) ∧
      (∀ z, ‖∑' i, (a i * w i) • g i z‖ ≤ B 0 * ∑' i, |a i|) ∧
      ∀ z, ‖fderiv ℝ (fun z => ∑' i, (a i * w i) • g i z) z‖ ≤ B 1 * ∑' i, |a i| := by
  have hterm : ∀ k i z,
      ‖iteratedFDeriv ℝ k (fun z => (a i * w i) • g i z) z‖ ≤ B k * |a i| := fun k i z => by
    rw [iteratedFDeriv_const_smul_apply' ((hg i).contDiffAt.of_le (mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_mul, mul_assoc, mul_comm (B k)]
    exact mul_le_mul_of_nonneg_left (hB k i z) (abs_nonneg _)
  have hs : ∀ i, ContDiff ℝ ∞ fun z => (a i * w i) • g i z := fun i => (hg i).const_smul _
  have h0 : ∀ i z, ‖(a i * w i) • g i z‖ ≤ B 0 * |a i| := fun i z => by
    simpa using hterm 0 i z
  have h1 : ∀ i z, ‖fderiv ℝ (fun z => (a i * w i) • g i z) z‖ ≤ B 1 * |a i| := fun i z => by
    rw [← norm_iteratedFDeriv_one]
    exact hterm 1 i z
  refine ⟨contDiff_tsum (v := fun k i => B k * |a i|) hs (fun k _ => ha.mul_left _)
    fun k i z _ => hterm k i z, fun z => .of_norm_bounded (ha.mul_left _) fun i => h0 i z,
    fun z => tsum_of_norm_bounded (ha.hasSum.mul_left _) fun i => h0 i z, fun z => ?_⟩
  rw [fderiv_tsum_apply (ha.mul_left _) (fun i => (hs i).differentiable (by simp)) h1
    (.of_norm_bounded (ha.mul_left _) fun i => h0 i z)]
  exact tsum_of_norm_bounded (ha.hasSum.mul_left _) fun i => h1 i z

omit [I.Boundaryless] in
/-- A chart agrees near a compact part of its source with a smooth map of the whole manifold. -/
theorem exists_contMDiff_eq_extChartAt (x₀ : M) {N : Set M} (hN : IsCompact N)
    (hNs : N ⊆ (extChartAt I x₀).source) :
    ∃ Θ : M → E, ContMDiff I 𝓘(ℝ, E) ∞ Θ ∧ ∀ x ∈ N, Θ =ᶠ[𝓝 x] extChartAt I x₀ := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hNL, hLs⟩ := exists_compact_between hN (isOpen_extChartAt_source x₀) hNs
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hN.isClosed hNL
  refine ⟨fun x => ρ x • extChartAt I x₀ x, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ (extChartAt I x₀).source
    · exact (ρ.contMDiff x).smul (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ : M => (0 : E)) ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLs h)] with y hy
      simp [hρ0 y hy]
  · filter_upwards [hρ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_smul]

variable [CompleteSpace V] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Weights for series of maps supported in a compact set.** -/
theorem exists_weights_tsum (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} (hK : IsCompact K)
    {f : ℕ → M → V} (hf : ∀ i, ContMDiff I 𝓘(ℝ, V) ∞ (f i)) (hfK : ∀ i, ∀ x ∉ K, f i x = 0) :
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧ ∃ B : ℝ, ∀ a : ℕ → ℝ, (Summable fun i => |a i|) →
      ContMDiff I 𝓘(ℝ, V) ∞ (fun x => ∑' i, (a i * w i) • f i x) ∧
      (∀ x, Summable fun i => (a i * w i) • f i x) ∧
      ∀ x, ‖∑' i, (a i * w i) • f i x‖ ≤ B * ∑' i, |a i| ∧ ∀ j,
        ‖frameDeriv e j (fun x => ∑' i, (a i * w i) • f i x) x‖ ≤ B * ∑' i, |a i| := by
  classical
  set φ : (q : M) → M → E := fun q x => extChartAt I q x
  have hball : ∀ q : M, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (φ q q) (2 * r) ⊆ (extChartAt I q).target := fun q => by
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target (I := I) q))
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero]⟩
  choose r hr hsub using hball
  choose χ hχ _ hχ1 L hL hLsub hχ0 using fun q : M =>
    exists_contDiff_eq_one_near (isCompact_closedBall (φ q q) (r q)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (lt_two_mul_self (hr q)))
  have hχt : ∀ q, tsupport (χ q) ⊆ L q := fun q =>
    closure_minimal (Function.support_subset_iff'.2 (hχ0 q)) (hL q).isClosed
  have hχc : ∀ q, HasCompactSupport (χ q) := fun q =>
    .of_support_subset_isCompact (hL q) (Function.support_subset_iff'.2 (hχ0 q))
  have hχtarget : ∀ q, tsupport (χ q) ⊆ (extChartAt I q).target := fun q =>
    ((hχt q).trans (hLsub q)).trans (Metric.ball_subset_closedBall.trans (hsub q))
  set g : M → ℕ → E → V := fun q i z => χ q z • f i ((extChartAt I q).symm z)
  have hg := fun q i => contDiff_bump_smul_chart (hχ q) (hχc q) (hχtarget q)
    (isOpen_extChartAt_target q) (hf i)
  choose C hC using fun q i => (hg q i).2
  -- finitely many compact pieces cover `K`
  set N : M → Set M := fun q => (extChartAt I q).symm '' Metric.closedBall (φ q q) (r q / 2)
  have hNsub : ∀ q, Metric.closedBall (φ q q) (r q / 2) ⊆ (extChartAt I q).target := fun q =>
    (Metric.closedBall_subset_closedBall (by linarith [hr q])).trans (hsub q)
  have hNc : ∀ q, IsCompact (N q) := fun q => (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm q).mono (hNsub q))
  have hNs : ∀ q, N q ⊆ (extChartAt I q).source := by
    rintro q _ ⟨z, hz, rfl⟩
    exact (extChartAt I q).map_target (hNsub q hz)
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover N fun q _ => by
    refine Filter.mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I := I) q)
      ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ (half_pos (hr q))))) fun x hx => ?_
    exact ⟨φ q x, hx.2, (extChartAt I q).left_inv hx.1⟩
  -- the weights
  set D : ℕ → ℕ → ℝ := fun k i => ∑ q ∈ t, |C q i k|
  set w : ℕ → ℝ := fun i => (1 + ∑ k ∈ Finset.range (i + 1), D k i)⁻¹
  have hD : ∀ k i, 0 ≤ D k i := fun k i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw : ∀ i, 0 < w i := fun i =>
    inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => hD k i))
  set B : ℕ → ℝ := fun k => 1 + ∑ i ∈ Finset.range k, w i * D k i
  have hB : ∀ q ∈ t, ∀ k i z, |w i| * ‖iteratedFDeriv ℝ k (g q i) z‖ ≤ B k := fun q hq k i z => by
    have h1 : w i * D k i ≤ B k := by
      rcases lt_or_ge i k with hik | hik
      · exact (Finset.single_le_sum (f := fun i => w i * D k i)
          (fun j _ => mul_nonneg (hw j).le (hD k j)) (Finset.mem_range.2 hik)).trans
            (le_add_of_nonneg_left zero_le_one)
      · refine le_trans ?_ (le_add_of_nonneg_right
          (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (hD k j)))
        rw [inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg one_pos
          (Finset.sum_nonneg fun l _ => hD l i)), mul_one]
        exact (Finset.single_le_sum (f := fun l => D l i) (fun l _ => hD l i)
          (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    rw [abs_of_pos (hw i)]
    exact (mul_le_mul_of_nonneg_left (((hC q i k z).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun q => |C q i k|) (fun _ _ => abs_nonneg _) hq)) (hw i).le).trans
        h1
  -- the maps near the pieces
  choose Θ hΘ hΘeq using fun q => exists_contMDiff_eq_extChartAt (I := I) q (hNc q) (hNs q)
  have hd : ∀ q j, Continuous (frameDeriv e j (Θ q)) := fun q j =>
    continuous_frameDeriv (continuousOn_univ.1 (he.contMDiffOn j).continuousOn) (hΘ q) (by simp)
  choose A hA using fun q j => (hNc q).exists_bound_of_continuousOn (hd q j).continuousOn
  refine ⟨w, hw, |B 0| + |B 1| * ∑ q ∈ t, ∑ j, |A q j|, fun a ha => ?_⟩
  set F : M → V := fun x => ∑' i, (a i * w i) • f i x
  set S := ∑' i, |a i|
  have hS : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  have hAS : 0 ≤ ∑ q ∈ t, ∑ j, |A q j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- at a point of a piece the series is the cut-off series of the chart
  have hloc : ∀ q ∈ t, ∀ x ∈ N q, F =ᶠ[𝓝 x] (fun z => ∑' i, (a i * w i) • g q i z) ∘ Θ q ∧
      ∀ᶠ y in 𝓝 x, ∀ i, f i y = g q i (Θ q y) := fun q _ x hx => by
    have hx1 : dist (φ q x) (φ q q) < r q := by
      obtain ⟨z, hz, rfl⟩ := hx
      rw [show φ q ((extChartAt I q).symm z) = z from (extChartAt I q).right_inv (hNsub q hz)]
      exact lt_of_le_of_lt hz (half_lt_self (hr q))
    have h : ∀ᶠ y in 𝓝 x, ∀ i, f i y = g q i (Θ q y) := by
      filter_upwards [hΘeq q x hx, (isOpen_extChartAt_source q).mem_nhds (hNs q hx),
        (continuousAt_extChartAt' (hNs q hx)).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hx1))] with y h1 h2 h3 i
      simp only [g, h1, (hχ1 q).self_of_nhdsSet _ (Metric.ball_subset_closedBall h3), one_smul,
        (extChartAt I q).left_inv h2]
    exact ⟨h.mono fun y hy => tsum_congr fun i => by rw [hy i], h⟩
  have hout : ∀ x ∉ K, F =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by
      simp [F, fun i => hfK i y hy]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ K
  · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (htK hx)
    obtain ⟨hG, -⟩ := contDiff_tsum_weighted (fun i => (hg q i).1) (hB q hq) ha
    exact ((hG.contMDiff.comp (hΘ q)) x).congr_of_eventuallyEq (hloc q hq x hxq).1
  · exact contMDiffAt_const.congr_of_eventuallyEq (hout x hx)
  · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (htK hx)
    obtain ⟨-, hsum, -⟩ := contDiff_tsum_weighted (fun i => (hg q i).1) (hB q hq) ha
    refine (hsum (Θ q x)).congr fun i => ?_
    rw [(hloc q hq x hxq).2.self_of_nhds i]
  · simp [fun i => hfK i x hx, summable_zero]
  · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (htK hx)
    obtain ⟨hG, -, h0, h1⟩ := contDiff_tsum_weighted (fun i => (hg q i).1) (hB q hq) ha
    refine ⟨?_, fun j => ?_⟩
    · show ‖F x‖ ≤ _
      rw [(hloc q hq x hxq).1.eq_of_nhds, Function.comp_apply]
      exact (h0 _).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hAS))) hS)
    · show ‖frameDeriv e j F x‖ ≤ _
      unfold frameDeriv
      rw [(hloc q hq x hxq).1.mfderiv_eq, mfderiv_comp x
        ((hG.differentiable (by simp)).differentiableAt.mdifferentiableAt)
        ((hΘ q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun z => ∑' i, (a i * w i) • g q i z) _)
        (frameDeriv e j (Θ q) x)).trans ?_
      refine (mul_le_mul (h1 _) ((hA q j x hxq).trans ((le_abs_self _).trans
        ((Finset.single_le_sum (f := fun j => |A q j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun q => ∑ j, |A q j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hq)))) (norm_nonneg _)
        ((norm_nonneg _).trans (h1 (Θ q x)))).trans ?_
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self _) hAS).trans
        (le_add_of_nonneg_left (abs_nonneg _))) hS
  · have hB0 : 0 ≤ (|B 0| + |B 1| * ∑ q ∈ t, ∑ j, |A q j|) * S :=
      mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hAS)) hS
    refine ⟨by simpa [F, fun i => hfK i x hx] using hB0, fun j => ?_⟩
    show ‖frameDeriv e j F x‖ ≤ _
    unfold frameDeriv
    rw [(hout x hx).mfderiv_eq, mfderiv_const]
    exact le_of_eq_of_le norm_zero hB0

end Manifold

end
