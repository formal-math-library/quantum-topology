/-
The limit of a squared velocity is square integrable across finitely many points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeightedEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PointCutoff
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removal of points

Let families `u n` with the inequalities of the squared norm of a velocity converge almost
everywhere on a slab, with bounded integrals of `u n` and of the errors, and bounded integrals of
`u n ^ 2` away from finitely many points.  The renormalised inequality, against cut-offs which
vanish near the points, passes to the limit, where the cubic term is absorbed on short intervals
of time.  As the gradients of the cut-offs tend to zero in `L⁴` the points disappear, and as the
height grows the limit becomes square integrable.

## Main results

* `FarTopology.InstantonClosed.sqrt_integral_sq_le_of_cutoff`: inequalities for cut-offs which
  tend to one.
* `FarTopology.InstantonClosed.tendsto_integral_of_sq_bounded`: limits with bounded squares.
* `FarTopology.InstantonClosed.IsFrameBochnerFamily.integrableOn_sq_of_tendsto`: removal of the
  points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Measure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The integral of a product is at most the product of the norms in `L²`. -/
theorem integral_mul_le_sqrt_mul_sqrt {g h : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ x, g x * h x ∂μ ≤ √(∫ x, g x ^ 2 ∂μ) * √(∫ x, h x ^ 2 ∂μ) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hg0) (ae_of_all _ hh0) (by simpa using hg) (by simpa using hh)
  simpa [Real.sqrt_eq_rpow] using this

/-- Nonnegative functions with bounded integrals converging almost everywhere have an integrable
limit with the same bound. -/
theorem integrable_of_tendsto_of_integral_le {G : ℕ → X → ℝ} {g : X → ℝ} {B : ℝ}
    (hG : ∀ n, Integrable (G n) μ) (h0 : ∀ n x, 0 ≤ G n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hB : ∀ n, ∫ x, G n x ∂μ ≤ B) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ B := by
  have hg := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hG n).1) hlim
  have hg0 : 0 ≤ᵐ[μ] g := hlim.mono fun x hx => ge_of_tendsto' hx fun n => h0 n x
  have hl : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x, atTop.liminf (fun n => ENNReal.ofReal (G n x)) ∂μ :=
          lintegral_congr_ae (hlim.mono fun x hx =>
            (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ atTop.liminf fun n => ∫⁻ x, ENNReal.ofReal (G n x) ∂μ :=
          lintegral_liminf_le' fun n => (hG n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hG n) (ae_of_all _ (h0 n))]
          exact ENNReal.ofReal_le_ofReal (hB n)
  have hint : Integrable g μ :=
    ⟨hg, (hasFiniteIntegral_iff_ofReal hg0).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hg0] at hl
  exact (ENNReal.ofReal_le_ofReal_iff
    ((integral_nonneg fun x => h0 0 x).trans (hB 0))).1 hl

/-- **Point removal.**  An inequality for cut-offs `c n` tending to one, with error the integral
of `g n * h`, holds without them when `g n` tends to zero in mean square and `h` is square
integrable. -/
theorem sqrt_integral_sq_le_of_cutoff {F h : X → ℝ} {c g : ℕ → X → ℝ} {a K : ℝ} (hK : 0 ≤ K)
    (hF : MemLp F 2 μ) (hc : ∀ n, AEStronglyMeasurable (c n) μ)
    (hc01 : ∀ n x, c n x ∈ Icc (0 : ℝ) 1)
    (hclim : ∀ᵐ x ∂μ, Tendsto (fun n => c n x) atTop (𝓝 1))
    (hg0 : ∀ n x, 0 ≤ g n x) (hg : ∀ n, MemLp (g n) 2 μ)
    (hglim : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 0))
    (hh0 : ∀ x, 0 ≤ h x) (hh : MemLp h 2 μ)
    (H : ∀ n, √(∫ x, (c n x * F x) ^ 2 ∂μ) ≤ a + K * ∫ x, g n x * h x ∂μ) :
    √(∫ x, F x ^ 2 ∂μ) ≤ a := by
  have h1 : Tendsto (fun n => ∫ x, (c n x * F x) ^ 2 ∂μ) atTop (𝓝 (∫ x, F x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => F x ^ 2)
      (fun n => ((hc n).mul hF.1).pow 2) (MemLp.integrable_sq hF) (fun n => ae_of_all _ fun x => ?_)
      (hclim.mono fun x hx => by simpa using (hx.mul_const (F x)).pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hc01 n x).1 (hc01 n x).2)
  have h2 : Tendsto (fun n => a + K * (√(∫ x, g n x ^ 2 ∂μ) * √(∫ x, h x ^ 2 ∂μ))) atTop
      (𝓝 a) := by
    simpa using (((hglim.sqrt).mul_const (√(∫ x, h x ^ 2 ∂μ))).const_mul K).const_add a
  exact le_of_tendsto_of_tendsto' h1.sqrt h2 fun n => (H n).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (integral_mul_le_sqrt_mul_sqrt (hg0 n) hh0 (hg n) hh) hK))

/-- Functions with bounded squares converging almost everywhere on a finite measure space have a
limit with integrable square and converging integrals. -/
theorem tendsto_integral_of_sq_bounded [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ} {B : ℝ}
    (hf2 : ∀ n, MemLp (f n) 2 μ) (hB : ∀ᶠ n in atTop, ∫ x, f n x ^ 2 ∂μ ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    MemLp g 2 μ ∧ Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hB
  obtain ⟨hg2, hgB⟩ := integrable_of_tendsto_of_integral_le
    (G := fun n x => f (n + n₀) x ^ 2) (g := fun x => g x ^ 2)
    (fun n => (hf2 (n + n₀)).integrable_sq) (fun n x => sq_nonneg _)
    (hlim.mono fun x hx => ((tendsto_add_atTop_iff_nat n₀).2 hx).pow 2)
    (fun n => hn₀ (n + n₀) (Nat.le_add_left _ _))
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf2 n).1) hlim
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).2 hg2
  refine ⟨hg, Metric.tendsto_atTop'.2 fun ε hε => ?_⟩
  set T := 8 * (|B| + 1) / ε
  have hT : 0 < T := by positivity
  have h0 : Tendsto (fun n => ∫ x, min |f n x - g x| T ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => T)
      (F := fun n x => min |f n x - g x| T) (f := fun _ => (0 : ℝ))
      (fun n => ((continuous_abs.min continuous_const).comp_aestronglyMeasurable
        ((hf2 n).1.sub hgm)))
      (integrable_const T) (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hT.le)]
        exact min_le_right _ _)
      (hlim.mono fun x hx => by
        have := ((hx.sub_const (g x)).abs.min (tendsto_const_nhds (x := T)))
        simpa [hT.le] using this)
    simpa using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h0.eventually (Iio_mem_nhds (half_pos hε))).and hB)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hmin, hBn⟩ := hN n hn.le
  have hd := (hf2 n).sub hg
  have hdi : Integrable (fun x => |f n x - g x|) μ := (hd.integrable one_le_two).abs
  have hmi : Integrable (fun x => min |f n x - g x| T) μ :=
    hdi.inf (integrable_const T)
  have hq : Integrable (fun x => (2 * f n x ^ 2 + 2 * g x ^ 2) / T) μ :=
    (((hf2 n).integrable_sq.const_mul 2).add (hg2.const_mul 2)).div_const T
  rw [Real.dist_eq, ← integral_sub ((hf2 n).integrable one_le_two) (hg.integrable one_le_two)]
  refine lt_of_le_of_lt ((abs_integral_le_integral_abs).trans (integral_mono hdi (hmi.add hq)
    fun x => ?_)) ?_
  · simp only [Pi.add_apply]
    rcases le_total |f n x - g x| T with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      have : |f n x - g x| ≤ (2 * f n x ^ 2 + 2 * g x ^ 2) / T := by
        rw [le_div_iff₀ hT]
        nlinarith [sq_abs (f n x - g x), sq_nonneg (f n x + g x), abs_nonneg (f n x - g x)]
      linarith
  · simp only [Pi.add_apply]
    rw [integral_add hmi hq, integral_div, integral_add ((hf2 n).integrable_sq.const_mul 2)
      (hg2.const_mul 2), integral_const_mul, integral_const_mul]
    have h1 : (2 * ∫ x, f n x ^ 2 ∂μ + 2 * ∫ x, g x ^ 2 ∂μ) / T ≤ ε / 2 := by
      rw [div_le_iff₀ hT]
      have : ε / 2 * T = 4 * (|B| + 1) := by simp only [T]; field_simp; ring
      linarith [le_abs_self B, abs_nonneg B]
    linarith

end Measure

/-- The renormalisations tend to the identity as the height grows. -/
theorem tendsto_renorm {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun m : ℕ => renorm ((m : ℝ) + 1) v) atTop (𝓝 v) := by
  have hl2 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have he : ∀ m : ℕ, renorm ((m : ℝ) + 1) v =
      2 * v / (√(1 + v / ((m : ℝ) + 1) ^ 2) + 1) := fun m => by
    set L := ((m : ℝ) + 1) ^ 2
    have hL : 0 < L := by positivity
    have hs : √(1 + v / L) ^ 2 = 1 + v / L := Real.sq_sqrt (by positivity)
    rw [renorm, eq_div_iff (by positivity)]
    calc 2 * L * (√(1 + v / L) - 1) * (√(1 + v / L) + 1)
        = 2 * L * (√(1 + v / L) ^ 2 - 1) := by ring
      _ = 2 * v := by rw [hs, add_sub_cancel_left]; field_simp
  simp only [he]
  have h1 : Tendsto (fun m : ℕ => √(1 + v / ((m : ℝ) + 1) ^ 2) + 1) atTop (𝓝 2) := by
    have h2 := (((tendsto_const_nhds (x := v)).div_atTop hl2).const_add 1).sqrt.add_const (1 : ℝ)
    rwa [add_zero, Real.sqrt_one, one_add_one_eq_two] at h2
  have h3 := (tendsto_const_nhds (x := 2 * v) (f := atTop (α := ℕ))).div h1 two_ne_zero
  rwa [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at h3

/-- The square of the renormalisation is at most a multiple of the argument. -/
theorem sq_renorm_le {l v : ℝ} (hv : 0 ≤ v) : renorm l v ^ 2 ≤ 4 * l ^ 2 * v :=
  calc renorm l v ^ 2 ≤ (2 * |l| * √v) ^ 2 :=
        pow_le_pow_left₀ (renorm_nonneg hv) (renorm_le_sqrt hv) 2
    _ = _ := by rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hv]; ring

/-- The renormalisation is continuous. -/
theorem continuous_renorm (l : ℝ) : Continuous (renorm l) := by unfold renorm; fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

variable (e : OrientedFrame o)

/-- A continuous function is integrable on a slab. -/
theorem integrable_slab {a₀ b₀ : ℝ} {f : ℝ × M → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  rw [show (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) =
    (volume.prod (frameVolume e.toFun)).restrict (Icc a₀ b₀ ×ˢ univ) by
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

/-- The integral of the slices of a continuous function supported in the times of a slab. -/
theorem integral_slices_eq_slab {a₀ b₀ : ℝ} {f : ℝ → M → ℝ}
    (hf : Continuous fun z : ℝ × M => f z.1 z.2) (h0 : ∀ t ∉ Icc a₀ b₀, ∀ x, f t x = 0) :
    ∫ t, ∫ x, f t x ∂frameVolume e.toFun =
      ∫ z, f z.1 z.2 ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  rw [integral_prod _ (integrable_slab e hf)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by simp [h0 t ht]).symm

omit [T2Space M] in
/-- An integrable function on a slab has small integral over a short interval of time about an
inner time. -/
theorem exists_short_interval {a₀ a b b₀ : ℝ} (ha : a₀ < a) (hb : b < b₀) {G : ℝ × M → ℝ}
    (hGi : Integrable G ((volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a b) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ δ > 0, Icc (t₁ - δ) (t₁ + δ) ⊆ Icc a₀ b₀ ∧
      ∫ z in Icc (t₁ - δ) (t₁ + δ) ×ˢ (univ : Set M), G z
        ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) ≤ ε₁ := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  set μ := (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) with hμ
  set s : ℕ → Set (ℝ × M) := fun k =>
    Icc (t₁ - ((k : ℝ) + 1)⁻¹) (t₁ + ((k : ℝ) + 1)⁻¹) ×ˢ univ with hs
  have h := tendsto_setIntegral_of_antitone (μ := μ) (f := G) (s := s)
    (fun k => measurableSet_Icc.prod MeasurableSet.univ) (fun i j hij => prod_mono_left (by
      have : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      exact Icc_subset_Icc (by linarith) (by linarith)))
    ⟨0, hGi.integrableOn⟩
  have hI : μ (⋂ k, s k) = 0 := by
    refine measure_mono_null (t := {t₁} ×ˢ univ) (fun z hz => ⟨?_, trivial⟩) ?_
    · simp only [mem_iInter, hs, mem_prod, mem_Icc, mem_univ, and_true] at hz
      refine mem_singleton_iff.2 (le_antisymm ?_ ?_)
      · exact le_of_forall_pos_le_add fun η hη => by
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
          rw [one_div] at hk
          linarith [(hz k).2]
      · exact le_of_forall_pos_le_add fun η hη => by
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
          rw [one_div] at hk
          linarith [(hz k).1]
    · rw [hμ, Measure.prod_prod,
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton t₁))
          bot_le, zero_mul]
  rw [setIntegral_measure_zero _ hI] at h
  have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨k, hk, hk2⟩ := ((h.eventually (Iio_mem_nhds hε₁)).and (h2.eventually
    (Iio_mem_nhds (lt_min (sub_pos.2 ha) (sub_pos.2 hb))))).exists
  refine ⟨((k : ℝ) + 1)⁻¹, by positivity, Icc_subset_Icc ?_ ?_, hk.le⟩
  · linarith [ht₁.1, (lt_min_iff.1 hk2).1]
  · linarith [ht₁.2, (lt_min_iff.1 hk2).2]

/-- Cut-offs about finitely many points tend to one almost everywhere, with gradients tending to
zero in `L⁴`. -/
theorem exists_pointCutoff_seq (F : Finset (ℝ × M)) (a₀ b₀ : ℝ) :
    ∃ η : ℕ → ℝ → M → ℝ, (∀ j, IsSmoothFamily (η j)) ∧ (∀ j t x, η j t x ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, ∀ z ∈ F, ∀ᶠ y : ℝ × M in 𝓝 z, η j y.1 y.2 = 0) ∧
      (∀ᵐ z ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun),
        Tendsto (fun j => η j z.1 z.2 ^ 2) atTop (𝓝 1)) ∧
      (∀ j, Continuous fun z : ℝ × M => cylinderGradSq e (η j) z.1 z.2) ∧
      Tendsto (fun j => ∫ z, cylinderGradSq e (η j) z.1 z.2 ^ 2
        ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) atTop (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  set μ := (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) with hμ
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hVex : ∀ z : ℝ × M, ∃ V : ℕ → Set (ℝ × M), (∀ j, V j ∈ 𝓝 z) ∧
      ∀ y, y ≠ z → ∀ᶠ j in atTop, y ∉ V j := fun z => by
    obtain ⟨V, hV⟩ := (𝓝 z).exists_antitone_basis
    refine ⟨V, fun j => hV.mem j, fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := hV.toHasBasis.mem_iff.1 (isOpen_compl_singleton.mem_nhds (Ne.symm hy))
    exact eventually_atTop.2 ⟨j, fun i hi hmem => (hj.2 (hV.antitone hi hmem)) rfl⟩
  choose V hV hVy using hVex
  choose η hηs hηI hη0 hη1 hηg using fun j : ℕ => exists_pointCutoff e F
    (U := ⋃ z ∈ F, V z j) (fun z hz => mem_of_superset (hV z j) (subset_biUnion_of_mem
      (u := fun z => V z j) hz)) (show (0 : ℝ) < ((j : ℝ) + 1)⁻¹ by positivity)
  have hγc : ∀ j, Continuous fun z : ℝ × M => cylinderGradSq e (η j) z.1 z.2 := fun j =>
    ((contMDiff_timeDeriv (hηs j)).continuous.pow 2).add (continuous_finsetSum _ fun i _ =>
      (contMDiff_deriv_family e (hηs j) i).continuous.pow 2)
  refine ⟨η, hηs, hηI, hη0, ?_, hγc, ?_⟩
  · have hnull : ∀ᵐ z ∂μ, z ∉ (F : Set (ℝ × M)) := by
      refine compl_mem_ae_iff.2 ((F.finite_toSet.measure_zero μ))
    filter_upwards [hnull] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_all_finset F).2 fun y hy =>
      hVy y z (fun he => hz (he ▸ hy))] with j hj
    rw [hη1 j z.1 z.2 (by simpa using hj), one_pow]
  · refine squeeze_zero (fun j => integral_nonneg fun z => sq_nonneg _) (fun j => ?_)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1)⁻¹),
      ofReal_integral_eq_lintegral_ofReal
        (integrable_slab e (f := fun z => cylinderGradSq e (η j) z.1 z.2 ^ 2) ((hγc j).pow 2))
        (ae_of_all _ fun z => sq_nonneg _)]
    refine le_trans ?_ (hηg j)
    rw [show (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) =
      (volume.prod (frameVolume e.toFun)).restrict (Icc a₀ b₀ ×ˢ univ) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact setLIntegral_le_lintegral _ _

variable {e}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The weight of the product of a cut-off in time with another one. -/
theorem sq_add_cylinderGradSq_timeCutoff_mul_le {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ)
    (hρI : ∀ t, ρ t ∈ Icc (0 : ℝ) 1) {η : ℝ → M → ℝ} (hηs : IsSmoothFamily η)
    (hηI : ∀ t x, η t x ∈ Icc (0 : ℝ) 1) (t : ℝ) (x : M) :
    (ρ t * η t x) ^ 2 + cylinderGradSq e (fun t x => ρ t * η t x) t x ≤
      ρ t ^ 2 + 2 * deriv ρ t ^ 2 + 2 * cylinderGradSq e η t x := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ht : deriv (fun s => ρ s * η s x) t =
      deriv ρ t * η t x + ρ t * deriv (fun s => η s x) t :=
    deriv_fun_mul (hρs.differentiable hd t) ((contDiff_time hηs x).differentiable hd t)
  have hi : ∀ i, frameDeriv e.toFun i (fun y => ρ t * η t y) x =
      ρ t * frameDeriv e.toFun i (η t) x := fun i => by
    rw [frameDeriv_fun_mul e.toFun i mdifferentiableAt_const
      ((contMDiff_slice hηs t x).mdifferentiableAt hd), frameDeriv_fun_const]
    ring
  obtain ⟨h1, h2⟩ := hηI t x
  have hη2 : η t x ^ 2 ≤ 1 := pow_le_one₀ h1 h2
  have hρ2 : ρ t ^ 2 ≤ 1 := pow_le_one₀ (hρI t).1 (hρI t).2
  have e0 : (ρ t * η t x) ^ 2 ≤ ρ t ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hη2
  have e1 : deriv (fun s => ρ s * η s x) t ^ 2 ≤
      2 * deriv ρ t ^ 2 + 2 * deriv (fun s => η s x) t ^ 2 := by
    rw [ht]
    nlinarith [sq_nonneg (deriv ρ t * η t x - ρ t * deriv (fun s => η s x) t),
      mul_le_of_le_one_right (sq_nonneg (deriv ρ t)) hη2,
      mul_le_of_le_one_left (sq_nonneg (deriv (fun s => η s x) t)) hρ2]
  have e2 : ∑ i, frameDeriv e.toFun i (fun y => ρ t * η t y) x ^ 2 ≤
      2 * ∑ i, frameDeriv e.toFun i (η t) x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [hi i, mul_pow]
      nlinarith [mul_le_of_le_one_left (sq_nonneg (frameDeriv e.toFun i (η t) x)) hρ2,
        sq_nonneg (frameDeriv e.toFun i (η t) x)]
  simp only [cylinderGradSq]
  linarith

/-- **The renormalised inequality on a slab**, before the absorption. -/
theorem IsFrameBochnerFamily.exists_sqrt_integral_renorm_le (e : OrientedFrame o) {R C : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) : ∃ Ar Aq : ℝ, 0 ≤ Ar ∧ 0 ≤ Aq ∧
      ∀ {Φ : ℝ → OrientedFrame o} {u p N W : ℝ → M → ℝ} {q : Fin 3 → ℝ → M → ℝ} {a₀ b₀ : ℝ},
      IsFrameBochnerFamily e Φ R C (Icc a₀ b₀) u p N W q → ∀ χ : ℝ → M → ℝ, IsSmoothFamily χ →
      (∀ t x, χ t x ^ 2 ≤ 1) → (∀ t ∉ Icc a₀ b₀, ∀ x, χ t x = 0) → ∀ l : ℝ, l ≠ 0 →
      √(∫ z, (χ z.1 z.2 ^ 2 * renorm l (u z.1 z.2)) ^ 2
          ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) ≤
        Ar * ((∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * renorm l (u z.1 z.2)
            ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) +
          ∫ z, W z.1 z.2 ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) +
        Aq * ∫ z, χ z.1 z.2 ^ 2 * (√(u z.1 z.2) * renorm l (u z.1 z.2))
          ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) := by
  obtain ⟨CS, hCS0, hCS⟩ := exists_integral_pow_four_cylinder_le e
  have hR' : 0 ≤ R := zero_le_one.trans hR
  set C₀ := 12 * R ^ 5 * (48 + 4 * C)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨√CS * (2 + 4 * C₀ * (20 * C₀ + 1)), √CS * (4 * C₀ ^ 2), by positivity, by positivity,
    fun {Φ u p N W q a₀ b₀} hd χ hχs hχ1 hχ0 l hl => ?_⟩
  set μ := (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)
  have hsub := hd.isCutoffSubsolution_renorm hC hl hχs
    (θ := fun t _ => max 0 (min 1 (min (t - a₀ + 1) (b₀ + 1 - t))))
    (a := a₀ - 1) (b := b₀ + 1) (by fun_prop) (fun t x => le_max_left _ _)
    (fun t ht x => ⟨hχ0 t (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩) x, by
      refine max_eq_left ?_
      rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)⟩)
    (fun t x hne => by
      have ht : t ∈ Icc a₀ b₀ := not_not.1 fun ht => hne (hχ0 t ht x)
      exact le_max_of_le_right (le_min le_rfl
        (le_min (by linarith [ht.1]) (by linarith [ht.2]))))
    fun t x hne => not_not.1 fun ht => hne (hχ0 t ht x)
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχs.continuous
  have huc : Continuous fun z : ℝ × M => u z.1 z.2 := hd.regular.1.continuous
  have hhc : Continuous fun z : ℝ × M => renorm l (u z.1 z.2) := (continuous_renorm l).comp huc
  have hwc : Continuous fun z : ℝ × M => renormWeight l (u z.1 z.2) * W z.1 z.2 :=
    hsub.regular.2.2.2.2.2.2.1
  have hWc : Continuous fun z : ℝ × M => W z.1 z.2 := hd.regular.2.2.2.2
  have hΓc : Continuous fun z : ℝ × M => χ z.1 z.2 ^ 2 + deriv (fun s => χ s z.2) z.1 ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ z.1) z.2 ^ 2 :=
    ((hχc.pow 2).add ((contMDiff_timeDeriv hχs).continuous.pow 2)).add
      (continuous_finsetSum _ fun i _ => (contMDiff_deriv_family e hχs i).continuous.pow 2)
  have hX := hsub.sqrt_integral_le hC₀ hCS0 hCS
  have hY := hsub.half_integral_le_cubic hC₀
  rw [integral_slices_eq_slab e (f := fun t x => χ t x ^ 4 * renorm l (u t x) ^ 2)
    (a₀ := a₀) (b₀ := b₀) ((hχc.pow 4).mul (hhc.pow 2)) fun t ht x => by simp [hχ0 t ht x]] at hX
  rw [integral_slices_eq_slab e
    (f := fun t x => χ t x ^ 2 * (√(u t x) * renorm l (u t x))) (a₀ := a₀) (b₀ := b₀)
    ((hχc.pow 2).mul (huc.sqrt.mul hhc)) fun t ht x => by simp [hχ0 t ht x]] at hY
  have hI : ∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * renorm l (u t x) +
        χ t x ^ 2 * (renormWeight l (u t x) * W t x) ∂frameVolume e.toFun ≤
      (∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * renorm l (u z.1 z.2) ∂μ) +
        ∫ z, W z.1 z.2 ∂μ := by
    rw [integral_slices_eq_slab e (f := fun t x => (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * renorm l (u t x) +
        χ t x ^ 2 * (renormWeight l (u t x) * W t x)) (a₀ := a₀) (b₀ := b₀)
      ((hΓc.mul hhc).add ((hχc.pow 2).mul hwc)) fun t ht x => by
        have ht0 : χ t = fun _ => 0 := funext (hχ0 t ht)
        have hd0 : deriv (fun s => χ s x) t = 0 := timeDeriv_eq_zero_of_notMem hχ0 ht x
        simp [hχ0 t ht x, hd0, ht0, frameDeriv_fun_const]]
    refine (integral_add (integrable_slab e (hΓc.mul hhc))
      (integrable_slab e ((hχc.pow 2).mul hwc))).trans_le (add_le_add ?_ ?_)
    · exact le_of_eq (integral_congr_ae (ae_of_all _ fun z => by
        simp only [Pi.mul_apply, cylinderGradSq, add_assoc]))
    · refine integral_mono (integrable_slab e ((hχc.pow 2).mul hwc)) (integrable_slab e hWc)
        fun z => ?_
      obtain ⟨hu, -, hW0⟩ := hd.nonneg z.1 z.2
      calc χ z.1 z.2 ^ 2 * (renormWeight l (u z.1 z.2) * W z.1 z.2)
          ≤ 1 * (1 * W z.1 z.2) :=
            mul_le_mul (hχ1 _ _) (mul_le_mul_of_nonneg_right (renormWeight_le_one hu) hW0)
              (mul_nonneg (renormWeight_pos hu).le hW0) zero_le_one
        _ = _ := by ring
  set I := ∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
    ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * renorm l (u t x) +
      χ t x ^ 2 * (renormWeight l (u t x) * W t x) ∂frameVolume e.toFun
  refine le_trans (le_of_eq ?_) (hX.trans ?_)
  · exact congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun z => by ring))
  set Q := ∫ z, χ z.1 z.2 ^ 2 * (√(u z.1 z.2) * renorm l (u z.1 z.2)) ∂μ
  calc √CS * (2 * I + 2 * C₀ * ∫ t, ∫ x, χ t x ^ 2 *
        (1 / 12 * (renormWeight l (u t x) * N t x) / R) ∂frameVolume e.toFun)
      ≤ √CS * (2 * I + 2 * C₀ * (2 * ((20 * C₀ + 1) * I + C₀ * Q))) := by
        gcongr
        linarith
    _ = √CS * (2 + 4 * C₀ * (20 * C₀ + 1)) * I + √CS * (4 * C₀ ^ 2) * Q := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hI (by positivity)) le_rfl

/-- **The limit inequality at one cut-off**, with the cubic term absorbed. -/
theorem sqrt_integral_renorm_le_of_tendsto {R C Ar Aq : ℝ} {Φ : ℕ → ℝ → OrientedFrame o}
    (hAr : 0 ≤ Ar) (hAq : 0 ≤ Aq)
    {u p N W : ℕ → ℝ → M → ℝ} {q : ℕ → Fin 3 → ℝ → M → ℝ} {a₀ b₀ E Q l : ℝ} (hl : l ≠ 0)
    {G : ℝ × M → ℝ} (hd : ∀ n,
      IsFrameBochnerFamily e (Φ n) R C (Icc a₀ b₀) (u n) (p n) (N n) (W n) (q n))
    {χ : ℝ → M → ℝ} (hχs : IsSmoothFamily χ) (hχ1 : ∀ t x, χ t x ^ 2 ≤ 1)
    (hA : ∀ n, √(∫ z, (χ z.1 z.2 ^ 2 * renorm l (u n z.1 z.2)) ^ 2
          ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) ≤
        Ar * ((∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * renorm l (u n z.1 z.2)
            ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) +
          ∫ z, W n z.1 z.2 ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) +
        Aq * ∫ z, χ z.1 z.2 ^ 2 * (√(u n z.1 z.2) * renorm l (u n z.1 z.2))
          ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun))
    (hEu : ∀ᶠ n in atTop,
      ∫ z, u n z.1 z.2 ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) ≤ E)
    (hEW : ∀ᶠ n in atTop,
      ∫ z, W n z.1 z.2 ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) ≤ E)
    (hG0 : ∀ z, 0 ≤ G z)
    (hGi : Integrable G ((volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)))
    (hGlim : ∀ᵐ z ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun),
      Tendsto (fun n => u n z.1 z.2) atTop (𝓝 (G z)))
    {K : Set (ℝ × M)} (hKm : MeasurableSet K) (hK0 : ∀ z ∉ K, χ z.1 z.2 = 0)
    (hQ : ∀ᶠ n in atTop, ∫ z in K, u n z.1 z.2 ^ 2
      ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) ≤ Q)
    {V : Set (ℝ × M)} (hVm : MeasurableSet V) (hV0 : ∀ z ∉ V, χ z.1 z.2 = 0)
    (hsmall : Aq * √(∫ z in V, G z
      ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) ≤ 1 / 2) :
    √(∫ z, (χ z.1 z.2 ^ 2 * renorm l (G z)) ^ 2
        ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) ≤
      2 * (Ar * ((∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * renorm l (G z)
          ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) + E)) ∧
      Integrable (fun z => (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * renorm l (G z))
        ((volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (volume.restrict (Icc a₀ b₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  set μ := (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) with hμ
  have hmem : ∀ {f : ℝ × M → ℝ}, Continuous f → MemLp f 2 μ := fun hf =>
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (integrable_slab e (hf.pow 2))
  have hu0 : ∀ n t x, 0 ≤ u n t x := fun n t x => ((hd n).nonneg t x).1
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n => (hd n).regular.1.continuous
  have hnc : ∀ n, Continuous fun z : ℝ × M => renorm l (u n z.1 z.2) := fun n =>
    (continuous_renorm l).comp (huc n)
  have hnlim : ∀ᵐ z ∂μ, Tendsto (fun n => renorm l (u n z.1 z.2)) atTop (𝓝 (renorm l (G z))) :=
    hGlim.mono fun z hz => ((continuous_renorm l).tendsto _).comp hz
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχs.continuous
  set Γ : ℝ × M → ℝ := fun z => χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2 with hΓ
  have hΓc : Continuous Γ := (hχc.pow 2).add
    (((contMDiff_timeDeriv hχs).continuous.pow 2).add (continuous_finsetSum _ fun i _ =>
      (contMDiff_deriv_family e hχs i).continuous.pow 2))
  obtain ⟨BΓ, hBΓ⟩ := ((isCompact_Icc (a := a₀) (b := b₀)).prod
    isCompact_univ).exists_bound_of_continuousOn hΓc.continuousOn
  obtain ⟨hL1, hT1⟩ := tendsto_integral_of_sq_bounded (μ := μ)
    (f := fun n z => Γ z * renorm l (u n z.1 z.2)) (g := fun z => Γ z * renorm l (G z))
    (B := BΓ ^ 2 * (4 * l ^ 2) * E) (fun n => hmem (hΓc.mul (hnc n)))
    (hEu.mono fun n hn' => by
      refine le_trans (integral_mono_ae (integrable_slab e ((hΓc.mul (hnc n)).pow 2))
        ((integrable_slab e (huc n)).const_mul (BΓ ^ 2 * (4 * l ^ 2))) ?_) ?_
      · rw [hμ, show (volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun) =
          (volume.prod (frameVolume e.toFun)).restrict (Icc a₀ b₀ ×ˢ univ) by
            rw [← Measure.prod_restrict, Measure.restrict_univ]]
        refine ae_restrict_of_forall_mem (measurableSet_Icc.prod MeasurableSet.univ)
          fun z hz => ?_
        simp only [mul_pow]
        have h1 : Γ z ^ 2 ≤ BΓ ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.1 (hBΓ z hz)).1]) (abs_le.1 (hBΓ z hz)).2
        exact (mul_le_mul h1 (sq_renorm_le (hu0 n z.1 z.2)) (sq_nonneg _)
          (sq_nonneg _)).trans_eq (by ring)
      · rw [integral_const_mul]
        gcongr)
    (hnlim.mono fun z hz => hz.const_mul (Γ z))
  obtain ⟨hL2, hT2⟩ := tendsto_integral_of_sq_bounded (μ := μ)
    (f := fun n z => χ z.1 z.2 ^ 2 * (√(u n z.1 z.2) * renorm l (u n z.1 z.2)))
    (g := fun z => χ z.1 z.2 ^ 2 * (√(G z) * renorm l (G z))) (B := 4 * l ^ 2 * Q)
    (fun n => hmem ((hχc.pow 2).mul ((huc n).sqrt.mul (hnc n))))
    (hQ.mono fun n hn' => by
      have hi : Integrable (K.indicator fun z => 4 * l ^ 2 * u n z.1 z.2 ^ 2) μ :=
        (integrable_slab e (continuous_const.mul ((huc n).pow 2))).indicator hKm
      refine (integral_mono (integrable_slab e
        (f := fun z => (χ z.1 z.2 ^ 2 * (√(u n z.1 z.2) * renorm l (u n z.1 z.2))) ^ 2)
        ((((hχc.pow 2).mul ((huc n).sqrt.mul (hnc n)))).pow 2)) hi fun z => ?_).trans ?_
      · by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]
          simp only [mul_pow, Real.sq_sqrt (hu0 n z.1 z.2)]
          calc (χ z.1 z.2 ^ 2) ^ 2 * (u n z.1 z.2 * renorm l (u n z.1 z.2) ^ 2)
              ≤ 1 * (u n z.1 z.2 * (4 * l ^ 2 * u n z.1 z.2)) :=
                mul_le_mul (pow_le_one₀ (sq_nonneg _) (hχ1 _ _))
                  (mul_le_mul_of_nonneg_left (sq_renorm_le (hu0 _ _ _)) (hu0 _ _ _))
                  (mul_nonneg (hu0 _ _ _) (sq_nonneg _)) zero_le_one
            _ = _ := by ring
        · simp [indicator_of_notMem hz, hK0 z hz]
      · rw [integral_indicator hKm, integral_const_mul]
        gcongr)
    (hGlim.mono fun z hz => ((((Real.continuous_sqrt.tendsto _).comp hz).mul
      (((continuous_renorm l).tendsto _).comp hz)).const_mul _))
  refine ⟨?_, hL1.integrable one_le_two⟩
  set R₁ := (∫ z, Γ z * renorm l (G z) ∂μ) + E
  set Q₁ := ∫ z, χ z.1 z.2 ^ 2 * (√(G z) * renorm l (G z)) ∂μ
  have hrhs := ((hT1.add_const E).const_mul Ar).add (hT2.const_mul Aq)
  have hX : √(∫ z, (χ z.1 z.2 ^ 2 * renorm l (G z)) ^ 2 ∂μ) ≤ Ar * R₁ + Aq * Q₁ := by
    refine le_of_forall_pos_le_add fun η' hη' => ?_
    obtain ⟨m, hm⟩ := eventually_atTop.1
      (hEW.and (hrhs.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη'))))
    have h1 : ∀ n ≥ m, √(∫ z, (χ z.1 z.2 ^ 2 * renorm l (u n z.1 z.2)) ^ 2 ∂μ) ≤
        Ar * R₁ + Aq * Q₁ + η' := fun n hn => by
      obtain ⟨hW, hlt⟩ := hm n hn
      exact ((hA n).trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) hAr)
        le_rfl)).trans (mem_Iio.1 hlt).le
    have h0 : 0 ≤ Ar * R₁ + Aq * Q₁ + η' := (Real.sqrt_nonneg _).trans (h1 m le_rfl)
    obtain ⟨-, hle⟩ := integrable_of_tendsto_of_integral_le
      (G := fun n z => (χ z.1 z.2 ^ 2 * renorm l (u (n + m) z.1 z.2)) ^ 2)
      (g := fun z => (χ z.1 z.2 ^ 2 * renorm l (G z)) ^ 2)
      (B := (Ar * R₁ + Aq * Q₁ + η') ^ 2)
      (fun n => integrable_slab e (((hχc.pow 2).mul (hnc _)).pow 2)) (fun n z => sq_nonneg _)
      (hnlim.mono fun z hz => (((tendsto_add_atTop_iff_nat m).2 hz).const_mul _).pow 2)
      fun n => (Real.sqrt_le_left h0).1 (h1 _ (Nat.le_add_left _ _))
    exact (Real.sqrt_le_left h0).2 hle
  -- absorption
  set P : ℝ × M → ℝ := fun z => χ z.1 z.2 ^ 2 * renorm l (G z) with hP
  set v : ℝ × M → ℝ := V.indicator fun z => √(G z) with hv
  have hhm : AEStronglyMeasurable (fun z => renorm l (G z)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hnc n).aestronglyMeasurable) hnlim
  have hPm : MemLp P 2 μ := (memLp_two_iff_integrable_sq
    ((hχc.pow 2).aestronglyMeasurable.mul hhm)).2 ((hGi.const_mul (4 * l ^ 2)).mono'
      (((hχc.pow 2).aestronglyMeasurable.mul hhm).pow 2) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        show |(χ z.1 z.2 ^ 2 * renorm l (G z)) ^ 2| ≤ _
        rw [abs_sq, mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (sq_nonneg _) (hχ1 z.1 z.2))).trans (sq_renorm_le (hG0 z))))
  have hv2eq : (fun z => v z ^ 2) = V.indicator G := funext fun z => by
    by_cases hz : z ∈ V
    · simp only [v, indicator_of_mem hz, Real.sq_sqrt (hG0 z)]
    · simp [v, indicator_of_notMem hz]
  have hvm : MemLp v 2 μ := (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hGi.1).indicator hVm)).2
      (by rw [hv2eq]; exact hGi.indicator hVm)
  have hQ1 : Q₁ ≤ √(∫ z, P z ^ 2 ∂μ) * √(∫ z in V, G z ∂μ) := by
    refine le_trans ?_ ((integral_mul_le_sqrt_mul_sqrt
      (fun z => mul_nonneg (sq_nonneg _) (renorm_nonneg (hG0 z)))
      (indicator_nonneg fun z _ => Real.sqrt_nonneg _) hPm hvm).trans
        (le_of_eq (by rw [hv2eq, integral_indicator hVm])))
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
    by_cases hz : z ∈ V
    · simp only [indicator_of_mem hz]; ring
    · simp [indicator_of_notMem hz, hV0 z hz]
  have h1 := mul_le_mul_of_nonneg_left hQ1 hAq
  have h2 := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg (∫ z, P z ^ 2 ∂μ))
  nlinarith [hX]

/-- **Points are removable**: the limit is square integrable across finitely many points. -/
theorem IsFrameBochnerFamily.integrableOn_sq_of_tendsto {R C : ℝ} {Φ : ℕ → ℝ → OrientedFrame o}
    (hR : 1 ≤ R) (hC : 0 ≤ C) {u p N W : ℕ → ℝ → M → ℝ} {q : ℕ → Fin 3 → ℝ → M → ℝ}
    {a₀ a b b₀ E : ℝ} {F : Finset (ℝ × M)} {g : ℝ × M → ℝ}
    (hd : ∀ n, IsFrameBochnerFamily e (Φ n) R C (Icc a₀ b₀) (u n) (p n) (N n) (W n) (q n))
    (ha : a₀ < a) (hb : b < b₀)
    (hEu : ∀ᶠ n in atTop, ∫ t in Icc a₀ b₀, ∫ x, u n t x ∂frameVolume e.toFun ≤ E)
    (hEW : ∀ᶠ n in atTop, ∫ t in Icc a₀ b₀, ∫ x, W n t x ∂frameVolume e.toFun ≤ E)
    (hlim : ∀ᵐ z ∂(volume.restrict (Icc a₀ b₀)).prod (frameVolume e.toFun),
      Tendsto (fun n => u n z.1 z.2) atTop (𝓝 (g z)))
    (hQ : ∀ K : Set (ℝ × M), IsCompact K → K ⊆ Icc a₀ b₀ ×ˢ univ → (∀ z ∈ F, z ∉ K) →
      ∃ Q : ℝ, ∀ᶠ n in atTop,
        ∫ z in K, u n z.1 z.2 ^ 2 ∂volume.prod (frameVolume e.toFun) ≤ Q) :
    IntegrableOn (fun z => g z ^ 2) (Icc a b ×ˢ univ) (volume.prod (frameVolume e.toFun)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := frameVolume e.toFun
  have : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  set μ := (volume.restrict (Icc a₀ b₀)).prod ν with hμ
  have hμP : μ = (volume.prod ν).restrict (Icc a₀ b₀ ×ˢ univ) := by
    rw [hμ, ← Measure.prod_restrict, Measure.restrict_univ]
  have : IsFiniteMeasure (volume.restrict (Icc a₀ b₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hu0 : ∀ n t x, 0 ≤ u n t x := fun n t x => ((hd n).nonneg t x).1
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n => (hd n).regular.1.continuous
  have hWc : ∀ n, Continuous fun z : ℝ × M => W n z.1 z.2 := fun n => (hd n).regular.2.2.2.2
  -- the nonnegative limit
  set G : ℝ × M → ℝ := fun z => max (g z) 0 with hGdef
  have hG0 : ∀ z, 0 ≤ G z := fun z => le_max_right _ _
  have hGlim : ∀ᵐ z ∂μ, Tendsto (fun n => u n z.1 z.2) atTop (𝓝 (G z)) := hlim.mono fun z hz =>
    (hz.max tendsto_const_nhds).congr fun n => max_eq_left (hu0 n z.1 z.2)
  have hEu' : ∀ᶠ n in atTop, ∫ z, u n z.1 z.2 ∂μ ≤ E := hEu.mono fun n hn => by
    rwa [integral_prod _ (integrable_slab e (huc n))]
  have hEW' : ∀ᶠ n in atTop, ∫ z, W n z.1 z.2 ∂μ ≤ E := hEW.mono fun n hn => by
    rwa [integral_prod _ (integrable_slab e (hWc n))]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hEu'
  obtain ⟨hGi, -⟩ := integrable_of_tendsto_of_integral_le (G := fun n z => u (n + n₀) z.1 z.2)
    (fun n => integrable_slab e (huc _)) (fun n z => hu0 _ _ _)
    (hGlim.mono fun z hz => (tendsto_add_atTop_iff_nat n₀).2 hz)
    (fun n => hn₀ _ (Nat.le_add_left _ _))
  obtain ⟨Ar, Aq, hAr, hAq, hA⟩ := IsFrameBochnerFamily.exists_sqrt_integral_renorm_le e hR hC
  obtain ⟨η, hηs, hηI, hη0, hclim, hγc, hγlim⟩ := exists_pointCutoff_seq e F a₀ b₀
  have hε₁ : (0 : ℝ) < (1 / (2 * Aq + 1)) ^ 2 := by positivity
  -- every time has an interval on which the limit is square integrable
  have hloc : ∀ t₁ ∈ Icc a b, ∃ δ > 0, Integrable
      ((Icc (t₁ - δ) (t₁ + δ) ×ˢ (univ : Set M)).indicator fun z => G z ^ 2) μ := by
    intro t₁ ht₁
    obtain ⟨δ, hδ, hδs, hδG⟩ := exists_short_interval e ha hb hGi ht₁ hε₁
    have hsmall : Aq * √(∫ z in Icc (t₁ - δ) (t₁ + δ) ×ˢ (univ : Set M), G z ∂μ) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδG) hAq).trans ?_
      rw [Real.sqrt_sq (by positivity), mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    set ρ : ContDiffBump t₁ := ⟨δ / 2, δ, by linarith, by linarith⟩ with hρ
    have hρout : ∀ t ∉ Icc (t₁ - δ) (t₁ + δ), ρ t = 0 := fun t ht => by
      refine ρ.zero_of_le_dist ?_
      rw [Real.dist_eq]
      rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    have hρ0 : ∀ t ∉ Icc a₀ b₀, ρ t = 0 := fun t ht => hρout t fun h => ht (hδs h)
    obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, ∀ t, ρ t ^ 2 + 2 * deriv ρ t ^ 2 ≤ K₁ := by
      have hdc : Continuous (deriv ρ) := (ρ.contDiff (n := 1)).continuous_deriv le_rfl
      obtain ⟨K, hK⟩ := ((ρ.continuous.pow 2).add
        (continuous_const.mul (hdc.pow 2))).bounded_above_of_compact_support
        (HasCompactSupport.intro (isCompact_Icc (a := t₁ - δ - 1) (b := t₁ + δ + 1)) fun t ht => by
          have ht' : t ∉ Icc (t₁ - δ) (t₁ + δ) := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
          have : deriv ρ t = 0 := (Filter.EventuallyEq.deriv_eq
            (eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht') hρout)).trans
              (deriv_const t (0 : ℝ))
          simp [hρout t ht', this])
      exact ⟨K, fun t => (le_abs_self _).trans (hK t)⟩
    set A₀ := 2 * Ar * (K₁ * (∫ z, G z ∂μ) + E)
    -- the bound at one height
    have hheight : ∀ l : ℝ, l ≠ 0 →
        √(∫ z, (ρ z.1 ^ 2 * renorm l (G z)) ^ 2 ∂μ) ≤ A₀ ∧
          Integrable (fun z => (ρ z.1 ^ 2 * renorm l (G z)) ^ 2) μ := by
      intro l hl
      have hhm : AEStronglyMeasurable (fun z => renorm l (G z)) μ :=
        (continuous_renorm l).comp_aestronglyMeasurable hGi.1
      have hh2 : MemLp (fun z => renorm l (G z)) 2 μ := (memLp_two_iff_integrable_sq hhm).2
        ((hGi.const_mul (4 * l ^ 2)).mono' (hhm.pow 2) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_renorm_le (hG0 z)))
      have hρ1 : ∀ z : ℝ × M, ρ z.1 ^ 2 ∈ Icc (0 : ℝ) 1 := fun z =>
        ⟨sq_nonneg _, pow_le_one₀ ρ.nonneg ρ.le_one⟩
      have hρc : Continuous fun z : ℝ × M => ρ z.1 ^ 2 :=
        (ρ.continuous.comp continuous_fst).pow 2
      have hFl2 : MemLp (fun z => ρ z.1 ^ 2 * renorm l (G z)) 2 μ := by
        refine hh2.mono (hρc.aestronglyMeasurable.mul hhm) (ae_of_all _ fun z => ?_)
        simp only [norm_mul, Real.norm_of_nonneg (hρ1 z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 z).2
      refine ⟨?_, hFl2.integrable_sq⟩
      refine sqrt_integral_sq_le_of_cutoff (c := fun j z => η j z.1 z.2 ^ 2)
        (g := fun j z => cylinderGradSq e (η j) z.1 z.2) (h := fun z => renorm l (G z))
        (K := 4 * Ar) (by positivity) hFl2
        (fun j => ((hηs j).continuous.pow 2).aestronglyMeasurable)
        (fun j z => ⟨sq_nonneg _, pow_le_one₀ (hηI j z.1 z.2).1 (hηI j z.1 z.2).2⟩) hclim
        (fun j z => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
        (fun j => (memLp_two_iff_integrable_sq (hγc j).aestronglyMeasurable).2
          (integrable_slab e ((hγc j).pow 2)))
        hγlim (fun z => renorm_nonneg (hG0 z)) hh2 fun j => ?_
      set χ : ℝ → M → ℝ := fun t x => ρ t * η j t x with hχ
      have hχs : IsSmoothFamily χ := (ρ.contDiff.contMDiff.comp contMDiff_fst).mul (hηs j)
      have hχ0 : ∀ t ∉ Icc a₀ b₀, ∀ x, χ t x = 0 := fun t ht x => by simp [hχ, hρ0 t ht]
      have hχ1 : ∀ t x, χ t x ^ 2 ≤ 1 := fun t x => by
        simp only [χ, mul_pow]
        exact mul_le_one₀ (hρ1 (t, x)).2 (sq_nonneg _)
          (pow_le_one₀ (hηI j t x).1 (hηI j t x).2)
      set K : Set (ℝ × M) := (Icc a₀ b₀ ×ˢ univ) \ interior {z | η j z.1 z.2 = 0} with hK
      have hKc : IsCompact K := (isCompact_Icc.prod isCompact_univ).diff isOpen_interior
      obtain ⟨Q, hQK⟩ := hQ K hKc sdiff_subset fun z hz hzK =>
        hzK.2 (mem_interior_iff_mem_nhds.2 (hη0 j z hz))
      have hK0 : ∀ z ∉ K, χ z.1 z.2 = 0 := fun z hz => by
        by_cases hz1 : z.1 ∈ Icc a₀ b₀
        · have h0 := interior_subset (not_not.1 fun h => hz ⟨⟨hz1, trivial⟩, h⟩ :
            z ∈ interior {z : ℝ × M | η j z.1 z.2 = 0})
          simp only [mem_ofPred_eq] at h0
          simp [χ, h0]
        · exact hχ0 _ hz1 _
      obtain ⟨hX, hL1⟩ := sqrt_integral_renorm_le_of_tendsto hAr hAq hl hd hχs hχ1
        (fun n => hA (hd n) χ hχs hχ1 hχ0 l hl) hEu' hEW' hG0 hGi hGlim hKc.measurableSet hK0
        (hQK.mono fun n hn => by
          show ∫ z in K, u n z.1 z.2 ^ 2 ∂μ ≤ Q
          rw [hμP, Measure.restrict_restrict hKc.measurableSet, inter_eq_left.2 sdiff_subset]
          exact hn)
        (V := Icc (t₁ - δ) (t₁ + δ) ×ˢ univ) (measurableSet_Icc.prod MeasurableSet.univ)
        (fun z hz => by simp [χ, hρout z.1 fun h => hz ⟨h, trivial⟩]) hsmall
      have hi1 : Integrable (fun z => K₁ * G z) μ := hGi.const_mul _
      have hi2 : Integrable
          (fun z => 2 * (cylinderGradSq e (η j) z.1 z.2 * renorm l (G z))) μ :=
        (((memLp_two_iff_integrable_sq (hγc j).aestronglyMeasurable).2
          (integrable_slab e ((hγc j).pow 2))).integrable_mul hh2).const_mul 2
      have hR1 : ∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * renorm l (G z) ∂μ ≤
          K₁ * (∫ z, G z ∂μ) +
            2 * ∫ z, cylinderGradSq e (η j) z.1 z.2 * renorm l (G z) ∂μ := by
        refine (integral_mono hL1 (hi1.add hi2) fun z => ?_).trans_eq ?_
        · have hK0' : 0 ≤ K₁ := le_trans (by positivity) (hK₁ 0)
          have hh0 := renorm_nonneg (l := l) (hG0 z)
          calc _ ≤ (K₁ + 2 * cylinderGradSq e (η j) z.1 z.2) * renorm l (G z) :=
                mul_le_mul_of_nonneg_right ((sq_add_cylinderGradSq_timeCutoff_mul_le ρ.contDiff
                  (fun t => ⟨ρ.nonneg, ρ.le_one⟩) (hηs j) (hηI j) z.1 z.2).trans
                    (add_le_add (hK₁ z.1) le_rfl)) hh0
            _ = K₁ * renorm l (G z) + 2 * (cylinderGradSq e (η j) z.1 z.2 * renorm l (G z)) := by
                ring
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (renorm_le hl (hG0 z)) hK0') le_rfl
        · simp only [Pi.add_apply]
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      refine le_trans (le_of_eq ?_) (hX.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hR1 le_rfl) hAr) zero_le_two).trans_eq ?_))
      · exact congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun z => by
          simp only [χ]; ring))
      · simp only [A₀]; ring
    -- the height grows
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hl : ∀ m : ℕ, ((m : ℝ) + 1) ≠ 0 := fun m => by positivity
    obtain ⟨hi, -⟩ := integrable_of_tendsto_of_integral_le (B := A₀ ^ 2)
      (G := fun (m : ℕ) z => (ρ z.1 ^ 2 * renorm ((m : ℝ) + 1) (G z)) ^ 2)
      (g := fun z => (ρ z.1 ^ 2 * G z) ^ 2) (fun m => (hheight _ (hl m)).2)
      (fun m z => sq_nonneg _)
      (ae_of_all _ fun z => ((tendsto_renorm (hG0 z)).const_mul _).pow 2)
      (fun m => (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans (hheight _ (hl m)).1)).1
        (hheight _ (hl m)).1)
    have hms : MeasurableSet (Icc (t₁ - δ / 2) (t₁ + δ / 2) ×ˢ (univ : Set M)) :=
      measurableSet_Icc.prod MeasurableSet.univ
    refine (hi.indicator hms).congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Icc (t₁ - δ / 2) (t₁ + δ / 2) ×ˢ (univ : Set M)
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have : ρ z.1 = 1 := ρ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        show |z.1 - t₁| ≤ δ / 2
        rw [abs_le]
        constructor <;> linarith [hz.1.1, hz.1.2])
      simp [this]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  -- finitely many intervals cover
  choose! δ hδ hδi using hloc
  obtain ⟨T, hT, hcov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
    (fun t => Icc (t - δ t) (t + δ t)) fun t ht => Icc_mem_nhds (by linarith [hδ t ht])
      (by linarith [hδ t ht])
  have hae : ∀ᵐ z ∂μ, g z = G z := by
    filter_upwards [hlim, hGlim] with z h1 h2 using tendsto_nhds_unique h1 h2
  have hU : IntegrableOn (fun z => G z ^ 2) (Icc a b ×ˢ univ) μ :=
    ((integrableOn_finset_iUnion (s := T)
      (t := fun t => Icc (t - δ t) (t + δ t) ×ˢ (univ : Set M))).2 fun t ht =>
        (integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).1
          (hδi t (hT t ht))).mono_set fun z hz => by
      obtain ⟨t, ht, htz⟩ := mem_iUnion₂.1 (hcov hz.1)
      exact mem_iUnion₂.2 ⟨t, ht, htz, trivial⟩
  have hab : Icc a b ×ˢ (univ : Set M) ⊆ Icc a₀ b₀ ×ˢ univ :=
    prod_mono_left (Icc_subset_Icc ha.le hb.le)
  have hU' : IntegrableOn (fun z => g z ^ 2) (Icc a b ×ˢ univ) μ :=
    hU.congr_fun_ae ((ae_restrict_of_ae hae).mono fun z hz => by simp only [hz])
  rwa [IntegrableOn, hμP, Measure.restrict_restrict (measurableSet_Icc.prod MeasurableSet.univ),
    inter_eq_left.2 hab] at hU'

end FarTopology.InstantonClosed
