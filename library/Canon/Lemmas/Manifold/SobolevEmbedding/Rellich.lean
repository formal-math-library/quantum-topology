/-
The compactness of the inclusion of `L²_1` in `L²` on a manifold with a frame, in a compact set.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Reading
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.Analysis.DiracSystem.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The compactness of Rellich on a manifold with a frame

On a manifold with a smooth frame a sequence of functions which vanish outside a common compact
set and are bounded in square mean together with their weak derivatives along the frame has a
subsequence that converges in square mean: in every chart of a finite cover the readings of the
cut off functions are close to smooth functions with a common compact support and bounded
derivatives.  On a closed manifold every sequence qualifies.

## Main results

* `Manifold.SobolevEmbedding.exists_subseq_tendsto_eLpNorm_of_compact`: the compactness.
* `Manifold.SobolevEmbedding.exists_subseq_tendsto_eLpNorm`: the case of a closed manifold.
-/

open MeasureTheory Set Module Function Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

/-- The subsequence along `φ` is Cauchy in square mean. -/
def IsSquareMeanCauchy {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (ν : Measure X)
    (u : ℕ → X → V) (φ : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → eLpNorm (u (φ i) - u (φ j)) 2 ν < δ

/-- A Cauchy subsequence stays Cauchy after passing to a further one. -/
theorem IsSquareMeanCauchy.comp {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} {u : ℕ → X → V} {φ ψ : ℕ → ℕ} (h : IsSquareMeanCauchy ν u φ)
    (hψ : StrictMono ψ) : IsSquareMeanCauchy ν u (φ ∘ ψ) := fun δ hδ => by
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨N, fun i hi j hj => hN _ (hi.trans hψ.le_apply) _ (hj.trans hψ.le_apply)⟩

/-- Properties that every subsequence has after refinement hold at once along one subsequence,
finitely many of them at a time. -/
theorem exists_strictMono_forall_mem {κ : Type*} (s : Finset κ) {P : κ → (ℕ → ℕ) → Prop}
    (h : ∀ c, ∀ ψ : ℕ → ℕ, ∃ φ, StrictMono φ ∧ P c (ψ ∘ φ))
    (hmono : ∀ c ψ φ, P c ψ → StrictMono φ → P c (ψ ∘ φ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ c ∈ s, P c φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert c s hc ih =>
    obtain ⟨φ, hφ, hφs⟩ := ih
    obtain ⟨χ, hχ, hcχ⟩ := h c φ
    refine ⟨φ ∘ χ, hφ.comp hχ, fun d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact hcχ
    · exact hmono d φ χ (hφs d hd) hχ

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {κ : Type*} [Fintype κ]

omit [NormedAddCommGroup E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] in
/-- The integral of the square is bounded by the square of the norm in square mean. -/
theorem integral_sq_le_of_eLpNorm_le {u : E → ℝ} (hu : MemLp u 2 μ) {R : ℝ} (hR : 0 ≤ R)
    (h : eLpNorm u 2 μ ≤ ENNReal.ofReal R) : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ R ^ 2 := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.ofReal_le_ofReal_iff hR] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at h
  exact (Real.sqrt_le_iff.1 h).2

/-- The compactness of Rellich for functions with weak derivatives along a basis and support in
one compact set. -/
theorem exists_subseq_cauchy_eLpNorm (b : Basis κ ℝ E) {K : Set E} (hK : IsCompact K)
    {W : ℕ → E → ℝ} {G : ℕ → κ → E → ℝ} (hW : ∀ n, MemLp (W n) 2 μ)
    (hW0 : ∀ n, ∀ x ∉ K, W n x = 0) (hG : ∀ n j, MemLp (G n j) 2 μ)
    (hder : ∀ n j, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (b j) * W n x ∂μ = -∫ x, ψ x * G n j x ∂μ)
    {A : ℝ≥0} (hWA : ∀ n, eLpNorm (W n) 2 μ ≤ A) (hGA : ∀ n j, eLpNorm (G n j) 2 μ ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSquareMeanCauchy μ W φ := by
  classical
  have hsmall : ∀ n, ∃ u : E → ℝ, (ContDiff ℝ ∞ u ∧ ∀ x ∉ cthickening 1 K, u x = 0) ∧
      eLpNorm (u - W n) 2 μ < ENNReal.ofReal (1 / (n + 1)) ∧
      ∀ j, eLpNorm ((fun x => fderiv ℝ u x (b j)) - G n j) 2 μ < 1 := by
    intro n
    obtain ⟨u, hu, hu2, hdu⟩ := exists_seq_contDiff_tendsto (μ := μ) (fun j => b j) (hW n) (hW0 n)
      (hG n) (hder n)
    have e1 := hu2.eventually (gt_mem_nhds
      (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1)) from ENNReal.ofReal_pos.2 (by positivity)))
    have e2 := eventually_all.2 fun j =>
      (hdu j).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))
    obtain ⟨m, h1, h2⟩ := (e1.and e2).exists
    exact ⟨u m, hu m, h1, h2⟩
  choose u hu hu2 hdu using hsmall
  set R : ℝ := A + 1
  have hR : 0 ≤ R := by positivity
  have hR' : (A : ℝ≥0∞) + 1 ≤ ENNReal.ofReal R := by
    rw [ENNReal.ofReal_add A.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
  have hum : ∀ n, AEStronglyMeasurable (u n) μ := fun n =>
    (hu n).1.continuous.aestronglyMeasurable
  have hcs : ∀ n, HasCompactSupport (u n) := fun n =>
    HasCompactSupport.intro hK.cthickening (hu n).2
  have hdc : ∀ n j, Continuous fun x => fderiv ℝ (u n) x (b j) := fun n j =>
    ((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : ∀ n, ∫ x, ‖u n x‖ ^ 2 ∂μ ≤ R ^ 2 := fun n => by
    refine integral_sq_le_of_eLpNorm_le
      ((hu n).1.continuous.memLp_of_hasCompactSupport (hcs n)) hR ?_
    refine le_trans ?_ hR'
    calc eLpNorm (u n) 2 μ = eLpNorm (u n - W n + W n) 2 μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (u n - W n) 2 μ + eLpNorm (W n) 2 μ :=
          eLpNorm_add_le ((hum n).sub (hW n).1) (hW n).1 one_le_two
      _ ≤ _ := by
          rw [add_comm (A : ℝ≥0∞)]
          refine add_le_add ((hu2 n).le.trans ?_) (hWA n)
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  have hD : ∀ n, ∑ j, ∫ x, ‖fderiv ℝ (u n) x (b j)‖ ^ 2 ∂μ ≤ Fintype.card κ • R ^ 2 := fun n =>
    Finset.sum_le_card_nsmul _ _ _ fun j _ => by
      refine integral_sq_le_of_eLpNorm_le ((hdc n j).memLp_of_hasCompactSupport
        ((hcs n).fderiv_apply ℝ (b j))) hR (le_trans ?_ hR')
      calc eLpNorm (fun x => fderiv ℝ (u n) x (b j)) 2 μ
          = eLpNorm ((fun x => fderiv ℝ (u n) x (b j)) - G n j + G n j) 2 μ := by
            rw [sub_add_cancel]
        _ ≤ _ := eLpNorm_add_le ((hdc n j).aestronglyMeasurable.sub (hG n j).1) (hG n j).1
            one_le_two
        _ ≤ _ := by rw [add_comm (A : ℝ≥0∞)]; exact add_le_add (hdu n j).le (hGA n j)
  obtain ⟨φ, hφ, hφc⟩ := DiracSystem.exists_subseq_cauchy_integral_norm_sq_of_basis b
    hK.cthickening (B := max (R ^ 2) (Fintype.card κ • R ^ 2))
    (fun n => (hu n).1.of_le (by simp)) (fun n => (hu n).2)
    (fun n => (h2 n).trans (le_max_left _ _)) fun n => (hD n).trans (le_max_right _ _)
  refine ⟨φ, hφ, fun δ hδ => ?_⟩
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (3 * r) < δ := by
    obtain ⟨q, hq, hqδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    have hq' : (0 : ℝ) < q := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hq)
    refine ⟨q / 3, by positivity, ?_⟩
    rwa [mul_div_cancel₀ _ three_ne_zero, ENNReal.ofReal_coe_nnreal]
  have hr0 := hr.le
  obtain ⟨N₁, hN₁⟩ := hφc (r ^ 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hr
  refine ⟨max N₁ N₂, fun i hi j hj => lt_of_le_of_lt ?_ hrδ⟩
  have he : ∀ k, max N₁ N₂ ≤ k → eLpNorm (u (φ k) - W (φ k)) 2 μ ≤ ENNReal.ofReal r := fun k hk => by
    refine (hu2 (φ k)).le.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hN₂.le))
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (((le_max_right _ _).trans hk).trans hφ.le_apply))
  have hm : eLpNorm (u (φ i) - u (φ j)) 2 μ ≤ ENNReal.ofReal r := by
    have hmem : MemLp (u (φ i) - u (φ j)) 2 μ :=
      ((hu _).1.continuous.memLp_of_hasCompactSupport (hcs _)).sub
        ((hu _).1.continuous.memLp_of_hasCompactSupport (hcs _))
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, Pi.sub_apply]
    exact Real.sqrt_le_iff.2 ⟨hr0,
      (hN₁ i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)).le⟩
  calc eLpNorm (W (φ i) - W (φ j)) 2 μ
      = eLpNorm ((W (φ i) - u (φ i)) + ((u (φ i) - u (φ j)) + (u (φ j) - W (φ j)))) 2 μ := by
        congr 1; abel
    _ ≤ eLpNorm (W (φ i) - u (φ i)) 2 μ +
          (eLpNorm (u (φ i) - u (φ j)) 2 μ + eLpNorm (u (φ j) - W (φ j)) 2 μ) := by
        refine (eLpNorm_add_le ((hW _).1.sub (hum _)) (((hum _).sub (hum _)).add
          ((hum _).sub (hW _).1)) one_le_two).trans (add_le_add le_rfl ?_)
        exact eLpNorm_add_le ((hum _).sub (hum _)) ((hum _).sub (hW _).1) one_le_two
    _ ≤ ENNReal.ofReal r + (ENNReal.ofReal r + ENNReal.ofReal r) := by
        refine add_le_add ?_ (add_le_add hm (he j hj))
        rw [eLpNorm_sub_comm]
        exact he i hi
    _ = ENNReal.ofReal (3 * r) := by
        rw [← ENNReal.ofReal_add hr0 hr0, ← ENNReal.ofReal_add hr0 (by linarith)]
        congr 1
        ring

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [SigmaCompactSpace M] in
/-- A subsequence that is Cauchy in square mean in one chart. -/
theorem exists_subseq_cauchy_cutoff (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) {f : ℕ → M → ℝ}
    {g : ℕ → ι → M → ℝ} (hf : ∀ n, MemLp (f n) 2 (frameVolume e))
    (hg : ∀ n i, MemLp (g n i) 2 (frameVolume e))
    (hfg : ∀ n i, IsWeakFrameDeriv he i (f n) (g n i)) {A : ℝ≥0}
    (hfA : ∀ n, eLpNorm (f n) 2 (frameVolume e) + ∑ i, eLpNorm (g n i) 2 (frameVolume e) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      IsSquareMeanCauchy (frameVolume e) (fun n x => χ x * f n x) φ := by
  classical
  set μ := (finBasis ℝ E).addHaar
  have hK : IsCompact (extChartAt I x₀ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono (by rwa [extChartAt_source]))
  choose c C hc hcv hC using fun j => exists_reading he x₀ hχ hχc hχs (finBasis ℝ E j)
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hχc.isCompact hχs
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_mul_le (frameVolume e) hχ.continuous hχc 2
  have hf0 : ∀ n, ∀ x ∉ tsupport χ, χ x * f n x = 0 := fun n x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  set W : ℕ → E → ℝ := fun n => chartExtend I x₀ fun x => χ x * f n x
  have hWb : ∀ n, MemLp (W n) 2 μ ∧ eLpNorm (W n) 2 μ ≤ (C₁ * C₂ * A : ℝ≥0) := fun n => by
    obtain ⟨hm, h1, -⟩ := hC₁ _ (hC₂ _ (hf n).1).1 (hf0 n)
    have hb : eLpNorm (W n) 2 μ ≤ (C₁ * C₂ * A : ℝ≥0) := by
      rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc]
      exact h1.trans (mul_le_mul' le_rfl ((hC₂ _ (hf n).1).2.trans
        (mul_le_mul' le_rfl (le_self_add.trans (hfA n)))))
    exact ⟨⟨hm, hb.trans_lt ENNReal.coe_lt_top⟩, hb⟩
  have hGb : ∀ n j, eLpNorm (fun y => ∑ i, c j i y *
      chartExtend I x₀ (cutoffDeriv e χ (f n) (g n) i) y) 2 μ ≤ ((∑ j, C j) * A : ℝ≥0) := by
    intro n j
    refine (hC j (f n) (g n) (hf n) (hg n) (hfg n)).2.2.1.trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ j))) (hfA n)
  obtain ⟨φ, hφ, hφc⟩ := exists_subseq_cauchy_eLpNorm (μ := μ) (finBasis ℝ E) hK (W := W)
    (fun n => (hWb n).1) (fun n y hy => chartExtend_eq_zero x₀ (hf0 n) hy)
    (fun n j => (hC j (f n) (g n) (hf n) (hg n) (hfg n)).2.1)
    (fun n j => (hC j (f n) (g n) (hf n) (hg n) (hfg n)).2.2.2)
    (A := max (C₁ * C₂ * A) ((∑ j, C j) * A))
    (fun n => (hWb n).2.trans (ENNReal.coe_le_coe.2 (le_max_left _ _)))
    fun n j => (hGb n j).trans (ENNReal.coe_le_coe.2 (le_max_right _ _))
  refine ⟨φ, hφ, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hφc (δ / (C₁ + 1)) (ENNReal.div_pos hδ.ne' (by simp))
  refine ⟨N, fun i hi j hj => ?_⟩
  obtain ⟨-, -, h2⟩ := hC₁ ((fun x => χ x * f (φ i) x) - fun x => χ x * f (φ j) x)
    ((hC₂ _ (hf _).1).1.sub (hC₂ _ (hf _).1).1) fun x hx => by
      simp [hf0 _ x hx]
  have hext : chartExtend I x₀ ((fun x => χ x * f (φ i) x) - fun x => χ x * f (φ j) x) =
      W (φ i) - W (φ j) := by
    unfold W chartExtend
    rw [← indicator_sub' (extChartAt I x₀).target]
    rfl
  rw [hext] at h2
  refine h2.trans_lt ?_
  rcases eq_or_ne C₁ 0 with h0 | h0
  · simp [h0, hδ]
  calc (C₁ : ℝ≥0∞) * eLpNorm (W (φ i) - W (φ j)) 2 μ < C₁ * (δ / (C₁ + 1)) :=
        ENNReal.mul_lt_mul_right (by simpa using h0) ENNReal.coe_ne_top (hN i hi j hj)
    _ ≤ (C₁ + 1) * (δ / (C₁ + 1)) := mul_le_mul' le_self_add le_rfl
    _ ≤ δ := ENNReal.mul_div_le

/-- **The compactness of Rellich.**  On a manifold with a frame a sequence of functions with
values in a finite-dimensional space which vanish outside one compact set, bounded in square mean
together with their weak derivatives, has a subsequence that converges in square mean. -/
theorem exists_subseq_tendsto_eLpNorm_of_compact {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ) {K : Set M}
    (hK : IsCompact K) {f : ℕ → M → V} {g : ℕ → ι → M → V}
    (hf : ∀ n, MemLp (f n) 2 (frameVolume e)) (hg : ∀ n i, MemLp (g n i) 2 (frameVolume e))
    (hfg : ∀ n i, IsWeakFrameDeriv he i (f n) (g n i)) (hf0 : ∀ n, ∀ x ∉ K, f n x = 0) {A : ℝ≥0}
    (hfA : ∀ n, eLpNorm (f n) 2 (frameVolume e) + ∑ i, eLpNorm (g n i) 2 (frameVolume e) ≤ A) :
    ∃ (φ : ℕ → ℕ) (F : M → V), StrictMono φ ∧ MemLp F 2 (frameVolume e) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - F) 2 (frameVolume e)) atTop (𝓝 0) := by
  classical
  set ν := frameVolume e
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L₀, hL₀, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) isClosed_univ
  have hfin : {c | (support (ρ c) ∩ L₀).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hL₀
  set χ : ↥(univ : Set M) → M → ℝ := fun c x => ρ c x * θ x
  have hχ : ∀ c, ContMDiff I 𝓘(ℝ) ∞ (χ c) := fun c => (ρ c).contMDiff.mul θ.contMDiff
  have hone : ∀ n x, (∑ c ∈ hfin.toFinset, χ c x) • f n x = f n x := fun n x => by
    by_cases hx : x ∈ K
    · have hxθ : θ x = 1 := (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
      rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨x, hc, interior_subset (hKL hx)⟩, ρ.sum_eq_one (mem_univ x), hxθ, one_mul, one_smul]
    · rw [hf0 n x hx, smul_zero]
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun k => (b.coord k).toContinuousLinearMap
  -- the cut off coordinates
  set P : Fin (finrank ℝ V) × (univ : Set M) → (ℕ → ℕ) → Prop :=
    fun p φ => IsSquareMeanCauchy ν (fun n x => χ p.2 x * L p.1 (f n x)) φ
  have hsub : ∀ p, ∀ ψ : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ P p (ψ ∘ φ) := by
    rintro ⟨k, c⟩ ψ
    obtain ⟨φ, hφ, hφc⟩ := exists_subseq_cauchy_cutoff he (c : M) (hχ c)
      (HasCompactSupport.intro hL₀ hθ0).mul_left (tsupport_mul_subset_left.trans (hρ c))
      (f := fun n x => L k (f (ψ n) x)) (g := fun n i x => L k (g (ψ n) i x))
      (fun n => (L k).comp_memLp' (hf _)) (fun n i => (L k).comp_memLp' (hg _ i))
      (fun n i => (hfg _ i).clm_comp (L k)) (A := ‖L k‖₊ * A) fun n => by
        rw [ENNReal.coe_mul]
        refine le_trans ?_ (mul_le_mul' le_rfl (hfA (ψ n)))
        rw [mul_add, Finset.mul_sum]
        exact add_le_add (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
            (ae_of_all _ fun x => (L k).le_opNNNorm _) _)
          (Finset.sum_le_sum fun i _ => eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
            (ae_of_all _ fun x => (L k).le_opNNNorm _) _)
    exact ⟨φ, hφ, hφc⟩
  obtain ⟨φ, hφ, hall⟩ := exists_strictMono_forall_mem
    (Finset.univ ×ˢ hfin.toFinset) hsub fun p ψ χ hp hχ => hp.comp hχ
  -- the subsequence is Cauchy
  have hcauchy : IsSquareMeanCauchy ν f φ := by
    intro δ hδ
    set S : ℝ≥0∞ := 1 + ∑ p ∈ Finset.univ ×ˢ hfin.toFinset, (‖b p.1‖₊ : ℝ≥0∞) with hS
    have hS0 : S ≠ 0 := by simp [hS]
    have hStop : S ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top⟩
    have hδ2 : 0 < δ / (2 * S) :=
      ENNReal.div_pos hδ.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hStop)
    have hev : ∀ᶠ N : ℕ in atTop, ∀ p ∈ Finset.univ ×ˢ hfin.toFinset, ∀ i, N ≤ i → ∀ j, N ≤ j →
        eLpNorm ((fun x => χ p.2 x * L p.1 (f (φ i) x)) - fun x => χ p.2 x * L p.1 (f (φ j) x))
          2 ν < δ / (2 * S) := by
      rw [Finset.eventually_all]
      intro p hp
      obtain ⟨N, hN⟩ := hall p hp _ hδ2
      exact eventually_atTop.2 ⟨N, fun M hM i hi j hj => hN i (hM.trans hi) j (hM.trans hj)⟩
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun i hi j hj => ?_⟩
    have hsum : f (φ i) - f (φ j) = ∑ p ∈ Finset.univ ×ˢ hfin.toFinset,
        fun x => (χ p.2 x * L p.1 (f (φ i) x) - χ p.2 x * L p.1 (f (φ j) x)) • b p.1 := by
      funext x
      rw [Finset.sum_apply, Finset.sum_product]
      simp only [← mul_sub, ← map_sub, ← Finset.sum_smul, ← Finset.sum_mul]
      have hrepr : ∀ v, ∑ k, L k v • b k = v := fun v => by simp [L, b.sum_repr]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, hrepr, smul_sub, hone, hone, Pi.sub_apply]
    have hterm : ∀ p : Fin (finrank ℝ V) × (univ : Set M), AEStronglyMeasurable
        (fun x => (χ p.2 x * L p.1 (f (φ i) x) - χ p.2 x * L p.1 (f (φ j) x)) • b p.1) ν := fun p =>
      ((((hχ p.2).continuous.aestronglyMeasurable.mul
        ((L p.1).continuous.comp_aestronglyMeasurable (hf _).1))).sub
        ((hχ p.2).continuous.aestronglyMeasurable.mul
          ((L p.1).continuous.comp_aestronglyMeasurable (hf _).1))).smul_const _
    have hle : eLpNorm (f (φ i) - f (φ j)) 2 ν ≤ S * (δ / (2 * S)) := by
      rw [hsum]
      refine (eLpNorm_sum_le (fun p _ => hterm p) one_le_two).trans ?_
      refine le_trans ?_ (mul_le_mul' (le_add_self : _ ≤ S) le_rfl)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (g := fun x => χ p.2 x * L p.1 (f (φ i) x) - χ p.2 x * L p.1 (f (φ j) x))
        (c := ‖b p.1‖₊) (ae_of_all _ fun x => by rw [nnnorm_smul, mul_comm]) _).trans ?_
      exact mul_le_mul' le_rfl (hN N le_rfl p hp i hi j hj).le
    rcases eq_or_ne δ ⊤ with rfl | hδtop
    · exact ((hf _).sub (hf _)).eLpNorm_lt_top
    refine hle.trans_lt ?_
    calc S * (δ / (2 * S)) = δ / 2 := by
          rw [mul_comm 2 S, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hS0 hStop]
      _ < δ := ENNReal.half_lt_self hδ.ne' hδtop
  -- the limit in `L²`
  set u : ℕ → Lp V 2 ν := fun n => (hf (φ n)).toLp (f (φ n))
  have hu : CauchySeq u := by
    rw [EMetric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := hcauchy δ hδ
    exact ⟨N, fun i hi j hj => by
      rw [Lp.edist_toLp_toLp]
      exact hN i hi j hj⟩
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨φ, G, hφ, Lp.memLp G, ?_⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => f (φ n)) (fun n => hf (φ n)) G
    (Lp.memLp G)).1 (by simpa [u] using hG)

omit [SigmaCompactSpace M] in
/-- **The compactness of Rellich on a closed manifold.** -/
theorem exists_subseq_tendsto_eLpNorm [CompactSpace M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ) {f : ℕ → M → V}
    {g : ℕ → ι → M → V} (hf : ∀ n, MemLp (f n) 2 (frameVolume e))
    (hg : ∀ n i, MemLp (g n i) 2 (frameVolume e))
    (hfg : ∀ n i, IsWeakFrameDeriv he i (f n) (g n i)) {A : ℝ≥0}
    (hfA : ∀ n, eLpNorm (f n) 2 (frameVolume e) + ∑ i, eLpNorm (g n i) 2 (frameVolume e) ≤ A) :
    ∃ (φ : ℕ → ℕ) (F : M → V), StrictMono φ ∧ MemLp F 2 (frameVolume e) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - F) 2 (frameVolume e)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_compact he isCompact_univ hf hg hfg
    (fun _ x hx => absurd (mem_univ x) hx) hfA

end Manifold.SobolevEmbedding
