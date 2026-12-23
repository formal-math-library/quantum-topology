/-
Gluing local approximations with two derivatives to one on a disc.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.JetGrowth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing local jet limits

A map that near every point of a closed disc is a uniform limit of smooth maps whose first
derivatives converge in `L⁴` and whose second ones converge in `L²` is one on the whole disc: the
local maps are glued by a partition of unity, whose derivatives cancel in the limit.

## Main results

* `Riemannian.Width.exists_isJetLimit_of_local`.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

/-- An integral of a power tending to zero on a set makes the norm of the restriction tend to
zero. -/
theorem tendsto_eLpNorm_indicator_of_integral_pow {F : Type*} [NormedAddCommGroup F] {k : ℕ}
    (hk : k ≠ 0) {B : Set ℂ} (hB : MeasurableSet B) {a : ℕ → ℂ → F}
    (ha : ∀ n, MemLp (a n) (k : ℝ≥0∞) (volume.restrict B))
    (hlim : Tendsto (fun n => ∫ z in B, ‖a n z‖ ^ k) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (B.indicator (a n)) (k : ℝ≥0∞) volume) atTop (𝓝 0) := by
  have e : ∀ n, eLpNorm (B.indicator (a n)) (k : ℝ≥0∞) volume =
      ENNReal.ofReal ((∫ z in B, ‖a n z‖ ^ k) ^ (k : ℝ)⁻¹) := fun n => by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB,
      (ha n).eLpNorm_eq_integral_rpow_norm (by simpa using hk) (ENNReal.natCast_ne_top k)]
    simp [Real.rpow_natCast]
  simp only [e]
  have h0 := ENNReal.tendsto_ofReal (hlim.rpow_const (p := (k : ℝ)⁻¹) (Or.inr (by positivity)))
  rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hk)), ENNReal.ofReal_zero] at h0

/-- Uniform convergence gives convergence of the norm on a bounded set. -/
theorem tendsto_eLpNorm_indicator_of_uniform {F : Type*} [NormedAddCommGroup F] {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {v : ℕ → ℂ → F} {f : ℂ → F}
    (h : TendstoUniformly v f atTop) (p : ℝ≥0∞) :
    Tendsto (fun n => eLpNorm (B.indicator (v n - f)) p volume) atTop (𝓝 0) := by
  simp only [eLpNorm_indicator_eq_eLpNorm_restrict hB]
  set M := (volume.restrict B) univ ^ p.toReal⁻¹
  have hM : M ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    rw [Measure.restrict_apply_univ]
    exact hBb.measure_lt_top.ne
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨d, hd, hde⟩ : ∃ d : ℝ, 0 < d ∧ M * ENNReal.ofReal d ≤ e := by
    have ht : Tendsto (fun d : ℝ => M * ENNReal.ofReal d) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0)))
        (Or.inr hM)
      simp only [id_eq, ENNReal.ofReal_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd1, hd2⟩ := ((ht.eventually (eventually_le_nhds he)).and
      eventually_mem_nhdsWithin).exists
    exact ⟨d, hd2, hd1⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 h d hd] with n hn
  refine (eLpNorm_le_of_ae_bound (Eventually.of_forall fun z => ?_)).trans hde
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hn z).le

/-- A norm bounded by finitely many functions whose norms tend to zero tends to zero. -/
theorem tendsto_eLpNorm_of_le_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {F : Type*}
    [NormedAddCommGroup F] {S : Set ℂ} (hS : MeasurableSet S) (g : ℕ → ℂ → F)
    (b : ι → ℕ → ℂ → ℝ) (hp : 1 ≤ p) (hbm : ∀ i n, AEStronglyMeasurable (b i n) volume)
    (hbt : ∀ i, Tendsto (fun n => eLpNorm (b i n) p volume) atTop (𝓝 0))
    (hle : ∀ n, ∀ z ∈ S, ‖g n z‖ ≤ ∑ i, b i n z) :
    Tendsto (fun n => eLpNorm (g n) p (volume.restrict S)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum Finset.univ fun i _ => hbt i) (fun _ => zero_le) fun n => ?_
  calc eLpNorm (g n) p (volume.restrict S) ≤ eLpNorm (∑ i, b i n) p (volume.restrict S) :=
        eLpNorm_mono_ae_real ((ae_restrict_mem hS).mono fun z hz => by simpa using hle n z hz)
    _ ≤ ∑ i, eLpNorm (b i n) p (volume.restrict S) :=
        eLpNorm_sum_le (fun i _ => (hbm i n).restrict) hp
    _ ≤ ∑ i, eLpNorm (b i n) p volume :=
        Finset.sum_le_sum fun i _ => eLpNorm_mono_measure _ Measure.restrict_le_self

/-- A multiple of norms tending to zero tends to zero. -/
theorem tendsto_eLpNorm_const_mul_norm {p : ℝ≥0∞} {F : Type*} [NormedAddCommGroup F] {C : ℝ}
    (hC : 0 ≤ C) {a : ℕ → ℂ → F}
    (ha : Tendsto (fun n => eLpNorm (a n) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => C * ‖a n z‖) p volume) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul ha
          (Or.inr (ENNReal.ofReal_ne_top (r := C)))) (fun _ => zero_le) fun n => ?_
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun z => by
    simp [abs_of_nonneg hC]) p

/-- Sums of functions with norms tending to zero. -/
theorem tendsto_eLpNorm_add {p : ℝ≥0∞} (a b : ℕ → ℂ → ℝ) (hp : 1 ≤ p)
    (ham : ∀ n, AEStronglyMeasurable (a n) volume) (hbm : ∀ n, AEStronglyMeasurable (b n) volume)
    (ha : Tendsto (fun n => eLpNorm (a n) p volume) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (b n) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n + b n) p volume) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ha.add hb) (fun _ => zero_le) fun n => eLpNorm_add_le (ham n) (hbm n) hp

/-- Finite partitions of unity near a disc, with the bounds and the cancellations used below. -/
theorem exists_disc_partition {ι : Type*} [Fintype ι] {R : ℝ} {U : ι → Set ℂ}
    (ho : ∀ i, IsOpen (U i)) (hb : ∀ i, Bornology.IsBounded (U i))
    (hcov : closedBall (0 : ℂ) (R + 1) ⊆ ⋃ i, U i) :
    ∃ φ : ι → ℂ → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i z, 0 ≤ φ i z) ∧
      (∀ i z, z ∉ U i → φ i z = 0 ∧ fderiv ℝ (φ i) z = 0 ∧
        fderiv ℝ (fderiv ℝ (φ i)) z = 0) ∧
      (∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
        |φ i z| ≤ C ∧ ‖fderiv ℝ (φ i) z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ ≤ C) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R + 1), ∑ i, φ i z = 1) ∧
      ∀ z ∈ ball (0 : ℂ) (R + 1), (∀ a, ∑ i, fderiv ℝ (φ i) z a = 0) ∧
        ∀ a b, ∑ i, fderiv ℝ (fderiv ℝ (φ i)) z a b = 0 := by
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_closedBall U
    ho hcov
  set φ : ι → ℂ → ℝ := fun i => ψ i
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => contMDiff_iff_contDiff.1 (ψ i).contMDiff
  have hφU : ∀ i, tsupport (φ i) ⊆ U i := hψ
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i =>
    (hb i).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      ((hφU i).trans subset_closure)
  have hφ1 : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (φ i)) := fun i => (hφ i).fderiv_right (by simp)
  have hsum1 : ∀ z ∈ closedBall (0 : ℂ) (R + 1), ∑ i, φ i z = 1 := fun z hz => by
    simpa [φ, finsum_eq_sum_of_fintype] using ψ.sum_eq_one hz
  have hsum0 : ∀ z ∈ ball (0 : ℂ) (R + 1), ∑ i, fderiv ℝ (φ i) z = 0 := fun z hz => by
    have he : (fun y => ∑ i, φ i y) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => hsum1 y (ball_subset_closedBall hy)
    rw [← fderiv_fun_sum fun i _ => (hφ i).differentiable (by simp) z, he.fderiv_eq,
      fderiv_fun_const]
    rfl
  have hsum00 : ∀ z ∈ ball (0 : ℂ) (R + 1), ∑ i, fderiv ℝ (fderiv ℝ (φ i)) z = 0 := fun z hz => by
    have he : (fun y => ∑ i, fderiv ℝ (φ i) y) =ᶠ[𝓝 z] fun _ => (0 : ℂ →L[ℝ] ℝ) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => hsum0 y hy
    rw [← fderiv_fun_sum fun i _ => (hφ1 i).differentiable (by simp) z, he.fderiv_eq,
      fderiv_fun_const]
    rfl
  have hball : ball (0 : ℂ) R ⊆ ball (0 : ℂ) (R + 1) := ball_subset_ball (by linarith)
  have hoff : ∀ i z, z ∉ U i → φ i z = 0 ∧ fderiv ℝ (φ i) z = 0 ∧
      fderiv ℝ (fderiv ℝ (φ i)) z = 0 := fun i z hz =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hφU i h),
      fderiv_of_notMem_tsupport ℝ fun h => hz (hφU i h),
      fderiv_of_notMem_tsupport ℝ fun h => hz (hφU i (tsupport_fderiv_subset ℝ h))⟩
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      |φ i z| ≤ C ∧ ‖fderiv ℝ (φ i) z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ ≤ C := fun i => by
    obtain ⟨a, ha⟩ := (hφc i).exists_bound_of_continuous (hφ i).continuous
    obtain ⟨b, hb⟩ := ((hφc i).fderiv ℝ).exists_bound_of_continuous (hφ1 i).continuous
    obtain ⟨c, hc⟩ := (((hφc i).fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
      ((hφ1 i).continuous_fderiv (by simp))
    refine ⟨|a| + |b| + |c|, by positivity, fun z => ⟨?_, ?_, ?_⟩⟩
    · have h := ha z
      rw [Real.norm_eq_abs] at h
      linarith [le_abs_self a, abs_nonneg b, abs_nonneg c]
    · linarith [hb z, le_abs_self b, abs_nonneg a, abs_nonneg c]
    · linarith [hc z, le_abs_self c, abs_nonneg b, abs_nonneg a]
  refine ⟨φ, hφ, fun i z => ψ.nonneg i z, hoff, hC, hsum1, fun z hz => ⟨fun a => ?_, fun a b => ?_⟩⟩
  · simpa only [sum_apply, zero_apply] using DFunLike.congr_fun (hsum0 z hz) a
  · simpa only [sum_apply, zero_apply] using
      DFunLike.congr_fun (DFunLike.congr_fun (hsum00 z hz) a) b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a cut off map. -/
theorem fderiv_fderiv_smul {φ : ℂ → ℝ} {w : ℂ → E} (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w)
    (z : ℂ) :
    fderiv ℝ (fun y => φ y • fderiv ℝ w y + (fderiv ℝ φ y).smulRight (w y)) z =
      φ z • fderiv ℝ (fderiv ℝ w) z + (fderiv ℝ φ z).smulRight (fderiv ℝ w z) +
        ((ContinuousLinearMap.smulRightL ℝ ℂ E).precompR ℂ (fderiv ℝ φ z) (fderiv ℝ w z) +
          (ContinuousLinearMap.smulRightL ℝ ℂ E).precompL ℂ (fderiv ℝ (fderiv ℝ φ) z) (w z)) := by
  have h1 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) z) z :=
    ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  exact (((hφ.differentiable (by simp) z).hasFDerivAt.smul h1).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ E).hasFDerivAt_of_bilinear h2
      (hw.differentiable (by simp) z).hasFDerivAt)).fderiv

/-- Uniform convergence on a larger disc gives the value fields of a jet limit. -/
theorem isJetLimit_of_uniform {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} (hf : Continuous f)
    {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E} {V : ℕ → ℂ → E} {R : ℝ} (hV : ∀ n, ContDiff ℝ ∞ (V n))
    (hunifV : ∀ e > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (R + 1), ‖V n z - f z‖ ≤ e)
    (hP : MemLp P 4 (volume.restrict (ball (0 : ℂ) R)))
    (hH : MemLp H 2 (volume.restrict (ball (0 : ℂ) R)))
    (ht1 : Tendsto (fun n => eLpNorm (fderiv ℝ (V n) - P) 4 (volume.restrict (ball (0 : ℂ) R)))
      atTop (𝓝 0))
    (ht2 : Tendsto (fun n => eLpNorm (fderiv ℝ (fderiv ℝ (V n)) - H) 2
      (volume.restrict (ball (0 : ℂ) R))) atTop (𝓝 0)) :
    IsJetLimit R V f P H := by
  have hball : ball (0 : ℂ) R ⊆ ball (0 : ℂ) (R + 1) := ball_subset_ball (by linarith)
  refine ⟨hV, ?_, ?_, hP, hH, ht1, ht2⟩
  · have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hunifV 1 one_pos)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
      hf.continuousOn
    have hb : ∀ n, ∃ B, ∀ z ∈ closedBall (0 : ℂ) (R + 1), ‖V n z‖ ≤ B := fun n =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn (hV n).continuous.continuousOn
    choose B hB using hb
    refine ⟨closedBall 0 (M + 1 + ∑ n ∈ Finset.range N, |B n|), isCompact_closedBall _ _,
      fun n z hz => mem_closedBall_zero_iff.2 ?_⟩
    have hz' : z ∈ closedBall (0 : ℂ) (R + 1) := ball_subset_closedBall (hball hz)
    have hs : 0 ≤ ∑ n ∈ Finset.range N, |B n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases lt_or_ge n N with hn | hn
    · have := Finset.single_le_sum (fun m _ => abs_nonneg (B m)) (Finset.mem_range.2 hn)
      linarith [hB n z hz', le_abs_self (B n), (norm_nonneg _).trans (hM z hz')]
    · linarith [norm_le_norm_add_norm_sub' (V n z) (f z), hN n hn z hz', hM z hz']
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    refine Metric.tendsto_atTop.2 fun e he => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hunifV (e / 2) (half_pos he))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    linarith [hN n hn z (ball_subset_closedBall (hball hz))]

/-- **Gluing.** -/
theorem exists_isJetLimit_of_local {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} (hf : Continuous f)
    (hP : AEStronglyMeasurable P volume) {R : ℝ}
    (hloc : ∀ z₀ ∈ closedBall (0 : ℂ) (R + 1), ∃ r > 0,
      IntegrableOn (fun z => ‖P z‖ ^ 4) (ball z₀ r) ∧
      ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), (∀ n, ContDiff ℝ ∞ (v n)) ∧
        MemLp H 2 (volume.restrict (ball z₀ r)) ∧ TendstoUniformly v f atTop ∧
        Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ (v n) z - P z‖ ^ 4) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ (fderiv ℝ (v n)) z - H z‖ ^ 2)
          atTop (𝓝 0)) :
    ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), IsJetLimit R v f P H := by
  choose! r hr hP4 v Hl hv hH hunif hd1 hd2 using hloc
  -- finitely many of the discs cover
  obtain ⟨t, htK, hcov⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).elim_nhds_subcover
    (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  set U : t → Set ℂ := fun i => ball (i : ℂ) (r i)
  have hcov' : closedBall (0 : ℂ) (R + 1) ⊆ ⋃ i, U i := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hzx⟩
  obtain ⟨φ, hφ, hφ0, hoff, hC, hsum1, hcancel⟩ :=
    exists_disc_partition (fun i : t => isOpen_ball (x := (i : ℂ)) (ε := r i))
      (fun i => isBounded_ball) hcov'
  have hz0 := fun z hz => (hcancel z hz).1
  have hz00 := fun z hz => (hcancel z hz).2
  have hφ1 : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (φ i)) := fun i => (hφ i).fderiv_right (by simp)
  have hball : ball (0 : ℂ) R ⊆ ball (0 : ℂ) (R + 1) := ball_subset_ball (by linarith)
  choose C hC0 hCb using hC
  set S := ContinuousLinearMap.smulRightL ℝ ℂ E
  -- the glued maps and their derivatives
  set w : t → ℕ → ℂ → E := fun i => v (i : ℂ)
  have hwS : ∀ i n, ContDiff ℝ ∞ (w i n) := fun i => hv i (htK i i.2)
  set V : ℕ → ℂ → E := fun n z => ∑ i, φ i z • w i n z
  have hV : ∀ n, ContDiff ℝ ∞ (V n) := fun n => ContDiff.sum fun i _ => (hφ i).smul (hwS i n)
  have hV1 : ∀ n, fderiv ℝ (V n) =
      fun z => ∑ i, (φ i z • fderiv ℝ (w i n) z + (fderiv ℝ (φ i) z).smulRight (w i n z)) :=
    fun n => funext fun z => (HasFDerivAt.fun_sum fun i _ =>
      ((hφ i).differentiable (by simp) z).hasFDerivAt.smul
        ((hwS i n).differentiable (by simp) z).hasFDerivAt).fderiv
  have hV2 : ∀ n z, fderiv ℝ (fderiv ℝ (V n)) z = ∑ i,
      (φ i z • fderiv ℝ (fderiv ℝ (w i n)) z + (fderiv ℝ (φ i) z).smulRight (fderiv ℝ (w i n) z) +
        (S.precompR ℂ (fderiv ℝ (φ i) z) (fderiv ℝ (w i n) z) +
          S.precompL ℂ (fderiv ℝ (fderiv ℝ (φ i)) z) (w i n z))) := fun n z => by
    rw [hV1, fderiv_fun_sum fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => fderiv_fderiv_smul (hφ i) (hwS i n) z
    · exact (((hφ i).differentiable (by simp) z).fun_smul
        (((hwS i n).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)).add
        (((ContinuousLinearMap.smulRightL ℝ ℂ E).hasFDerivAt_of_bilinear
          ((hφ1 i).differentiable (by simp) z).hasFDerivAt
          ((hwS i n).differentiable (by simp) z).hasFDerivAt).differentiableAt)
  set H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E := fun z => ∑ i : t, φ i z • (U i).indicator (Hl (i : ℂ)) z
  -- the local errors
  set e0 : t → ℕ → ℂ → E := fun i n => (U i).indicator (w i n - f)
  set e1 : t → ℕ → ℂ → ℂ →L[ℝ] E := fun i n => (U i).indicator (fderiv ℝ (w i n) - P)
  set e2 : t → ℕ → ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E := fun i n =>
    (U i).indicator (fderiv ℝ (fderiv ℝ (w i n)) - Hl (i : ℂ))
  have hP' : ∀ i : t, MemLp P 4 (volume.restrict (U i)) := fun i => by
    refine (integrable_norm_rpow_iff hP.restrict (by norm_num) (by norm_num)).1 ?_
    simpa [Real.rpow_natCast, IntegrableOn] using hP4 i (htK i i.2)
  have hfin : ∀ i : t, IsFiniteMeasure (volume.restrict (U i)) := fun i =>
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hm : ∀ {F : Type _} [NormedAddCommGroup F] (g : ℂ → F), Continuous g → ∀ (p : ℝ≥0∞) (i : t),
      MemLp g p (volume.restrict (U i)) := fun {F} _ g hg p i => by
    have := hfin i
    obtain ⟨B, hB⟩ := (isCompact_closedBall (i : ℂ) (r i)).exists_bound_of_continuousOn hg.continuousOn
    refine MemLp.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hB z (ball_subset_closedBall hz)
  have he1m : ∀ i n, MemLp (fderiv ℝ (w i n) - P) 4 (volume.restrict (U i)) := fun i n =>
    (hm _ ((hwS i n).continuous_fderiv (by simp)) 4 i).sub (hP' i)
  have he2m : ∀ i n, MemLp (fderiv ℝ (fderiv ℝ (w i n)) - Hl (i : ℂ)) 2 (volume.restrict (U i)) :=
    fun i n => (hm _ (((hwS i n).fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)) 2 i).sub
      (hH i (htK i i.2))
  have h0t : ∀ i p, Tendsto (fun n => eLpNorm (e0 i n) p volume) atTop (𝓝 0) := fun i p =>
    tendsto_eLpNorm_indicator_of_uniform measurableSet_ball isBounded_ball (hunif i (htK i i.2)) p
  have h1t : ∀ i, Tendsto (fun n => eLpNorm (e1 i n) 4 volume) atTop (𝓝 0) := fun i => by
    have h := tendsto_eLpNorm_indicator_of_integral_pow (k := 4) (B := U i) (by norm_num)
      measurableSet_ball (a := fun n => fderiv ℝ (w i n) - P) (fun n => he1m i n)
      (hd1 i (htK i i.2))
    exact h
  have h1t2 : ∀ i, Tendsto (fun n => eLpNorm (e1 i n) 2 volume) atTop (𝓝 0) := fun i => by
    have h4 := h1t i
    simp only [e1, eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (measurableSet_ball
      (x := (i : ℂ)) (ε := r i)), U] at h4 ⊢
    set M : ℝ≥0∞ := (volume.restrict (ball (i : ℂ) (r i))) univ ^
      (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)
    have hMt : M ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top.ne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const h4 (Or.inr hMt)) (fun _ => zero_le) fun n => ?_
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (he1m i n).aestronglyMeasurable
  have h2t : ∀ i, Tendsto (fun n => eLpNorm (e2 i n) 2 volume) atTop (𝓝 0) := fun i => by
    have h := tendsto_eLpNorm_indicator_of_integral_pow (k := 2) (B := U i) two_ne_zero
      measurableSet_ball (a := fun n => fderiv ℝ (fderiv ℝ (w i n)) - Hl (i : ℂ))
      (fun n => he2m i n) (hd2 i (htK i i.2))
    exact h
  -- the identities on the disc
  have hdiff1 : ∀ n, ∀ z ∈ ball (0 : ℂ) (R + 1), fderiv ℝ (V n) z - P z =
      ∑ i, (φ i z • e1 i n z + (fderiv ℝ (φ i) z).smulRight (e0 i n z)) := fun n z hz => by
    rw [hV1]
    have e : ∀ i, φ i z • e1 i n z + (fderiv ℝ (φ i) z).smulRight (e0 i n z) =
        (φ i z • fderiv ℝ (w i n) z + (fderiv ℝ (φ i) z).smulRight (w i n z)) -
          (φ i z • P z + (fderiv ℝ (φ i) z).smulRight (f z)) := fun i => by
      by_cases hzi : z ∈ U i
      · ext a
        simp [e0, e1, indicator_of_mem hzi, smul_sub]
        abel
      · simp [hoff i z hzi]
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    ext a
    simp [-Finset.univ_eq_attach, Finset.sum_add_distrib, ← Finset.sum_smul, sum_apply,
      hsum1 z (ball_subset_closedBall hz), hz0 z hz a]
  have hdiff2 : ∀ n, ∀ z ∈ ball (0 : ℂ) (R + 1), fderiv ℝ (fderiv ℝ (V n)) z - H z = ∑ i,
      (φ i z • e2 i n z + (fderiv ℝ (φ i) z).smulRight (e1 i n z) +
        (S.precompR ℂ (fderiv ℝ (φ i) z) (e1 i n z) +
          S.precompL ℂ (fderiv ℝ (fderiv ℝ (φ i)) z) (e0 i n z))) := fun n z hz => by
    rw [hV2]
    have e : ∀ i, (φ i z • e2 i n z + (fderiv ℝ (φ i) z).smulRight (e1 i n z) +
        (S.precompR ℂ (fderiv ℝ (φ i) z) (e1 i n z) +
          S.precompL ℂ (fderiv ℝ (fderiv ℝ (φ i)) z) (e0 i n z))) =
        (φ i z • fderiv ℝ (fderiv ℝ (w i n)) z + (fderiv ℝ (φ i) z).smulRight (fderiv ℝ (w i n) z) +
          (S.precompR ℂ (fderiv ℝ (φ i) z) (fderiv ℝ (w i n) z) +
            S.precompL ℂ (fderiv ℝ (fderiv ℝ (φ i)) z) (w i n z))) -
          (φ i z • (U i).indicator (Hl (i : ℂ)) z + (fderiv ℝ (φ i) z).smulRight (P z) +
            (S.precompR ℂ (fderiv ℝ (φ i) z) (P z) +
              S.precompL ℂ (fderiv ℝ (fderiv ℝ (φ i)) z) (f z))) := fun i => by
      by_cases hzi : z ∈ U i
      · ext a b
        simp [e0, e1, e2, indicator_of_mem hzi, smul_sub, map_sub]
        abel
      · simp [hoff i z hzi]
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    ext a b
    simp [-Finset.univ_eq_attach, H, S, Finset.sum_add_distrib, ← Finset.sum_smul, sum_apply,
      hz0 z hz a, hz0 z hz b, hz00 z hz a b]
  -- convergence
  have hmU : ∀ i : t, MeasurableSet (U i) := fun i => measurableSet_ball
  have hm0 : ∀ i n, AEStronglyMeasurable (e0 i n) volume := fun i n =>
    ((hwS i n).continuous.sub hf).aestronglyMeasurable.indicator (hmU i)
  have hm1 : ∀ i n, AEStronglyMeasurable (e1 i n) volume := fun i n =>
    (aestronglyMeasurable_indicator_iff (hmU i)).2 (he1m i n).aestronglyMeasurable
  have hm2 : ∀ i n, AEStronglyMeasurable (e2 i n) volume := fun i n =>
    (aestronglyMeasurable_indicator_iff (hmU i)).2 (he2m i n).aestronglyMeasurable
  set μ := volume.restrict (ball (0 : ℂ) R)
  have hS1 : ‖S‖ ≤ 1 := ContinuousLinearMap.norm_smulRightL_le
  have hnR : ∀ (l : ℂ →L[ℝ] ℝ) (A : ℂ →L[ℝ] E), ‖S.precompR ℂ l A‖ ≤ ‖l‖ * ‖A‖ := fun l A => by
    refine ((S.precompR ℂ).le_opNorm₂ l A).trans ?_
    have := (ContinuousLinearMap.norm_precompR_le (Eₗ := ℂ) S).trans hS1
    calc ‖S.precompR ℂ‖ * ‖l‖ * ‖A‖ ≤ 1 * ‖l‖ * ‖A‖ := by gcongr
      _ = _ := by rw [one_mul]
  have hnL : ∀ (l : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x : E), ‖S.precompL ℂ l x‖ ≤ ‖l‖ * ‖x‖ := fun l x => by
    refine ((S.precompL ℂ).le_opNorm₂ l x).trans ?_
    have := (ContinuousLinearMap.norm_precompL_le (Eₗ := ℂ) S).trans hS1
    calc ‖S.precompL ℂ‖ * ‖l‖ * ‖x‖ ≤ 1 * ‖l‖ * ‖x‖ := by gcongr
      _ = _ := by rw [one_mul]
  have ht1 : Tendsto (fun n => eLpNorm (fderiv ℝ (V n) - P) 4 μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le_sum measurableSet_ball _ (fun i n => (fun z => C i * ‖e1 i n z‖) + fun z => C i * ‖e0 i n z‖) (by norm_num)
      (fun i n => ((hm1 i n).norm.const_mul _).add ((hm0 i n).norm.const_mul _))
      (fun i => tendsto_eLpNorm_add _ _ (by norm_num) (fun n => (hm1 i n).norm.const_mul _)
        (fun n => (hm0 i n).norm.const_mul _) (tendsto_eLpNorm_const_mul_norm (hC0 i) (h1t i)) (tendsto_eLpNorm_const_mul_norm (hC0 i) (h0t i 4)))
      fun n z hz => ?_
    rw [Pi.sub_apply, hdiff1 n z (hball hz)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_)
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, Pi.add_apply]
    gcongr
    exacts [(hCb i z).1, (hCb i z).2.1]
  have ht2 : Tendsto (fun n => eLpNorm (fderiv ℝ (fderiv ℝ (V n)) - H) 2 μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le_sum measurableSet_ball _ (fun i n => (fun z => C i * ‖e2 i n z‖) +
        ((fun z => C i * ‖e1 i n z‖) + ((fun z => C i * ‖e1 i n z‖) + fun z => C i * ‖e0 i n z‖)))
      (by norm_num)
      (fun i n => ((hm2 i n).norm.const_mul _).add (((hm1 i n).norm.const_mul _).add
        (((hm1 i n).norm.const_mul _).add ((hm0 i n).norm.const_mul _))))
      (fun i => tendsto_eLpNorm_add _ _ (by norm_num) (fun n => (hm2 i n).norm.const_mul _)
        (fun n => ((hm1 i n).norm.const_mul _).add (((hm1 i n).norm.const_mul _).add
          ((hm0 i n).norm.const_mul _))) (tendsto_eLpNorm_const_mul_norm (hC0 i) (h2t i))
        (tendsto_eLpNorm_add _ _ (by norm_num) (fun n => (hm1 i n).norm.const_mul _)
          (fun n => ((hm1 i n).norm.const_mul _).add ((hm0 i n).norm.const_mul _))
          (tendsto_eLpNorm_const_mul_norm (hC0 i) (h1t2 i)) (tendsto_eLpNorm_add _ _ (by norm_num) (fun n => (hm1 i n).norm.const_mul _)
            (fun n => (hm0 i n).norm.const_mul _) (tendsto_eLpNorm_const_mul_norm (hC0 i) (h1t2 i)) (tendsto_eLpNorm_const_mul_norm (hC0 i) (h0t i 2)))))
      fun n z hz => ?_
    rw [Pi.sub_apply, hdiff2 n z (hball hz)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨ha, hb, hc⟩ := hCb i z
    simp only [Pi.add_apply]
    rw [← add_assoc (C i * ‖e2 i n z‖)]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_smul, Real.norm_eq_abs]; gcongr
    · rw [ContinuousLinearMap.norm_smulRight_apply]; gcongr
    · exact (hnR _ _).trans (by gcongr)
    · exact (hnL _ _).trans (by gcongr)
  -- the limit data
  have hfinR : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hH2 : MemLp H 2 μ := by
    refine (memLp_finsetSum Finset.univ fun i _ => MemLp.mono (f := fun z => φ i z •
      (U i).indicator (Hl (i : ℂ)) z) (((memLp_indicator_iff_restrict (hmU i)).2
        (hH i (htK i i.2))).norm.const_mul (C i)) ((hφ i).continuous.aestronglyMeasurable.smul
        ((aestronglyMeasurable_indicator_iff (hmU i)).2 (hH i (htK i i.2)).aestronglyMeasurable))
        (Eventually.of_forall fun z => ?_)).restrict _
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_norm, Real.norm_of_nonneg (hC0 i)]
    gcongr
    exact (hCb i z).1
  have hPR : MemLp P 4 μ := by
    refine ((memLp_finsetSum Finset.univ fun (i : t) _ =>
      ((memLp_indicator_iff_restrict (hmU i)).2 (hP' i)).norm).restrict _).mono hP.restrict
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov' (ball_subset_closedBall (hball hz)))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc ‖P z‖ = ‖(U i).indicator P z‖ := by rw [indicator_of_mem hi]
      _ ≤ _ := Finset.single_le_sum (fun j _ => norm_nonneg ((U j).indicator P z))
          (Finset.mem_univ i)
  have hunifV : ∀ e > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (R + 1), ‖V n z - f z‖ ≤ e := by
    intro e he
    filter_upwards [eventually_all.2 fun i : t =>
      Metric.tendstoUniformly_iff.1 (hunif i (htK i i.2)) e he] with n hn z hz
    have : V n z - f z = ∑ i, φ i z • (w i n z - f z) := by
      simp [-Finset.univ_eq_attach, V, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hsum1 z hz]
    rw [this]
    calc ‖∑ i, φ i z • (w i n z - f z)‖ ≤ ∑ i, φ i z * e :=
          norm_sum_le_of_le _ fun i _ => by
            rw [norm_smul, Real.norm_of_nonneg (hφ0 i z)]
            refine mul_le_mul_of_nonneg_left ?_ (hφ0 i z)
            rw [← dist_eq_norm, dist_comm]
            exact (hn i z).le
      _ = e := by rw [← Finset.sum_mul, hsum1 z hz, one_mul]
  exact ⟨V, H, isJetLimit_of_uniform hf hV hunifV hPR hH2 ht1 ht2⟩

end Riemannian.Width
