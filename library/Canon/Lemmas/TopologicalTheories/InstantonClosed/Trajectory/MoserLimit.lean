/-
The weighted estimate of a limit of velocities across finitely many points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MoserConvergence
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MoserStep
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PointCutoff
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeightedEnergy
import Canon.Lemmas.Manifold.Divergence.Frame

/-!
# The weighted estimate of a limit

Let squared norms `uₙ` on a slab satisfy, with each weight `(u / (1 + u / l)) ^ k`, the inequality
of Bochner type, converge almost everywhere to `u` with bounded squares in mean off finitely many
points, and let their errors converge in mean there.  If `u` is in square mean on the whole slab, it
satisfies the weighted estimate there: the points have capacity zero, the term `√u h` is absorbed
whatever its size, and the height `l` goes to infinity.

## Main definitions

* `FarTopology.InstantonClosed.slabMeasure`: the measure of a slab.
* `FarTopology.InstantonClosed.IsVelocityLimit`: the hypotheses on a sequence and its limit.

## Main results

* `FarTopology.InstantonClosed.IsVelocityLimit.integrable_pow_two_mul`: integrability to a power
  gives it to twice the power, with a bound.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Manifold Real

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  [MeasurableSpace M] [BorelSpace M]

/-- The measure of the slab `(a, b) × M`. -/
def slabMeasure (e : OrientedFrame o) (a b : ℝ) : Measure (ℝ × M) :=
  (volume.restrict (Ioo a b)).prod (frameVolume e.toFun)

/-- The sequence `un`, with errors `Wn`, satisfies on the slab the inequality of Bochner type
with every weight, with constants polynomial in the power, and converges to `u`, with error `W`,
off the finite set `S`. -/
structure IsVelocityLimit (e : OrientedFrame o) (c : ℝ) (m : ℕ) (a b K : ℝ) (S : Finset (ℝ × M))
    (un Wn : ℕ → ℝ → M → ℝ) (u W : ℝ → M → ℝ) : Prop where
  /-- The constants are nonnegative. -/
  nonneg_const : 0 ≤ c ∧ 0 ≤ K
  /-- The sequence is continuous. -/
  continuous_seq : ∀ n, (Continuous fun z : ℝ × M => un n z.1 z.2) ∧
    Continuous fun z : ℝ × M => Wn n z.1 z.2
  /-- The functions are nonnegative. -/
  nonneg : ∀ t x, (∀ n, 0 ≤ un n t x ∧ 0 ≤ Wn n t x) ∧ 0 ≤ u t x ∧ 0 ≤ W t x
  /-- Convergence almost everywhere. -/
  tendsto_seq : ∀ᵐ z ∂slabMeasure e a b, Tendsto (fun n => un n z.1 z.2) atTop (𝓝 (u z.1 z.2))
  /-- The limit is in square mean on the slab. -/
  integrable_sq : Integrable (fun z => u z.1 z.2 ^ 2) (slabMeasure e a b)
  /-- The sequence is bounded in square mean off the points. -/
  bounded_sq : ∀ s : Set (ℝ × M), IsCompact s → s ⊆ Ioo a b ×ˢ univ → (∀ z ∈ S, z ∉ s) →
    ∃ B, ∀ᶠ n in atTop, ∫ z in s, un n z.1 z.2 ^ 2 ∂slabMeasure e a b ≤ B
  /-- The error of the limit is in mean on the slab. -/
  integrable_error : Integrable (fun z => W z.1 z.2) (slabMeasure e a b)
  /-- The errors converge in mean off the points. -/
  tendsto_error : ∀ s : Set (ℝ × M), IsCompact s → s ⊆ Ioo a b ×ˢ univ → (∀ z ∈ S, z ∉ s) →
    Tendsto (fun n => ∫ z in s, |Wn n z.1 z.2 - W z.1 z.2| ∂slabMeasure e a b) atTop (𝓝 0)
  /-- On almost every slice every power of the error is at most that of `K max u 1` in mean. -/
  slice_error : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo a b)),
    ∫⁻ x, ENNReal.ofReal (W t x ^ (k + 1)) ∂frameVolume e.toFun ≤
      ENNReal.ofReal (K ^ (k + 1)) *
        ∫⁻ x, ENNReal.ofReal (max (u t x) 1 ^ (k + 1)) ∂frameVolume e.toFun
  /-- The inequality of Bochner type with every weight. -/
  subsolution : ∀ (n k : ℕ) (l : ℝ), 0 < l → ∀ χ : ℝ → M → ℝ, IsSmoothFamily χ →
    ∀ a₁ b₁ : ℝ, a < a₁ → b₁ < b → (∀ t ∉ Icc a₁ b₁, ∀ x, χ t x = 0) →
      ∃ (a' b' : ℝ) (p G θ : ℝ → M → ℝ) (q : Fin 3 → ℝ → M → ℝ),
        IsCutoffSubsolution e (c * (k + 1) ^ m) a' b' (un n)
          (fun t x => powerPrimitive l k (un n t x)) p G
          (fun t x => powerWeight l k (un n t x) * Wn n t x) θ χ q

variable {e : OrientedFrame o} {c K a b : ℝ} {m : ℕ} {S : Finset (ℝ × M)}
  {un Wn : ℕ → ℝ → M → ℝ} {u W : ℝ → M → ℝ}
  [T2Space M] [CompactSpace M]

omit [T2Space M] in
theorem isFiniteMeasure_slabMeasure (e : OrientedFrame o) (a b : ℝ) :
    IsFiniteMeasure (slabMeasure e a b) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  unfold slabMeasure
  infer_instance

omit [T2Space M] in
/-- The slab measure restricted to a set of times is a product. -/
theorem slabMeasure_restrict (e : OrientedFrame o) (a b : ℝ) (J : Set ℝ) :
    (slabMeasure e a b).restrict (J ×ˢ univ) =
      ((volume.restrict (Ioo a b)).restrict J).prod (frameVolume e.toFun) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  rw [slabMeasure, ← Measure.prod_restrict, Measure.restrict_univ]

/-- An iterated integral of a continuous function with support in time inside the slab is its
integral over the slab. -/
theorem integral_slices_eq_integral_slab {F : ℝ → M → ℝ}
    (hF : Continuous fun z : ℝ × M => F z.1 z.2) {a₁ b₁ : ℝ} (ha : a < a₁) (hb : b₁ < b)
    (h0 : ∀ t ∉ Icc a₁ b₁, ∀ x, F t x = 0) :
    ∫ t, ∫ x, F t x ∂frameVolume e.toFun = ∫ z, F z.1 z.2 ∂slabMeasure e a b := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have := isFiniteMeasure_slabMeasure e a b
  have hs : HasCompactSupport fun z : ℝ × M => F z.1 z.2 :=
    HasCompactSupport.intro (isCompact_Icc.prod isCompact_univ) fun z hz =>
      h0 z.1 (fun h => hz ⟨h, mem_univ _⟩) z.2
  rw [slabMeasure, integral_prod _ (hF.integrable_of_hasCompactSupport hs),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => h0 t (fun h => ht ?_) x)
  exact ⟨ha.trans_le h.1, h.2.trans_lt hb⟩

/-- The factor of the integral of the cut-off and the error in the estimate. -/
def limitFactor (CS C₀ : ℝ) : ℝ := √CS * (2 + 4 * C₀ * (20 * C₀ + 1))

/-- The factor of the potential in the estimate. -/
def potentialFactor (CS C₀ : ℝ) : ℝ := 4 * √CS * C₀ ^ 2

namespace IsVelocityLimit

/-- The estimate with a cut-off which vanishes near the points, in the limit. -/
theorem sqrt_integral_le_of_avoid (h : IsVelocityLimit e c m a b K S un Wn u W) {CS : ℝ}
    (hCS0 : 0 ≤ CS) (hCS : ∀ (f : ℝ → M → ℝ) (a b : ℝ), IsSmoothFamily f →
      (∀ t ∉ Icc a b, ∀ x, f t x = 0) → ∫ t, ∫ x, f t x ^ 4 ∂frameVolume e.toFun ≤
        CS * (∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
          ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂frameVolume e.toFun) ^ 2)
    (k : ℕ) {l : ℝ} (hl : 0 < l) {χ : ℝ → M → ℝ} (hχ : IsSmoothFamily χ) {a₁ b₁ : ℝ}
    (ha : a < a₁) (hb : b₁ < b) (hχ0 : ∀ t ∉ Icc a₁ b₁, ∀ x, χ t x = 0)
    (hS : ∀ z ∈ S, ∀ᶠ z' : ℝ × M in 𝓝 z, χ z'.1 z'.2 = 0) :
    √(∫ z, χ z.1 z.2 ^ 4 * powerPrimitive l k (u z.1 z.2) ^ 2 ∂slabMeasure e a b) ≤
      limitFactor CS (c * (k + 1) ^ m) * ((∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) *
          powerPrimitive l k (u z.1 z.2) ∂slabMeasure e a b) +
        ∫ z, χ z.1 z.2 ^ 2 * (powerWeight l k (u z.1 z.2) * W z.1 z.2) ∂slabMeasure e a b) +
      potentialFactor CS (c * (k + 1) ^ m) *
        ∫ z, χ z.1 z.2 ^ 2 * (√(u z.1 z.2) * powerPrimitive l k (u z.1 z.2))
          ∂slabMeasure e a b := by
  have := isFiniteMeasure_slabMeasure e a b
  obtain ⟨hc, -⟩ := h.nonneg_const
  set C₀ := c * (k + 1) ^ m
  have hC₀ : 0 ≤ C₀ := by positivity
  set ν := slabMeasure e a b
  set H := powerPrimitive l k
  set φ := powerWeight l k
  set E : ℝ × M → ℝ := fun z => χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2 with hE
  -- continuity, support and bounds of the factors
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχ.continuous
  have hχtc : Continuous fun z : ℝ × M => deriv (fun s => χ s z.2) z.1 :=
    (contMDiff_timeDeriv hχ).continuous
  have hχic : ∀ i, Continuous fun z : ℝ × M => frameDeriv e.toFun i (χ z.1) z.2 :=
    fun i => (contMDiff_deriv_family e hχ i).continuous
  have hEc : Continuous E := by simp only [hE, cylinderGradSq]; fun_prop
  have hE0 : ∀ t ∉ Icc a₁ b₁, ∀ x, E (t, x) = 0 := fun t ht x => by
    simp [E, cylinderGradSq, hχ0 t ht x, timeDeriv_eq_zero_of_notMem hχ0 ht x,
      show χ t = fun _ => (0 : ℝ) from funext (hχ0 t ht), frameDeriv_fun_const]
  have hbd : ∀ {g : ℝ × M → ℝ}, Continuous g → (∀ t ∉ Icc a₁ b₁, ∀ x, g (t, x) = 0) →
      ∃ Γ, 0 ≤ Γ ∧ ∀ z, |g z| ≤ Γ := by
    intro g hg hg0
    obtain ⟨Γ, hΓ⟩ := (hg.bounded_above_of_compact_support (HasCompactSupport.intro
      (isCompact_Icc.prod isCompact_univ) fun z hz => hg0 z.1 (fun h => hz ⟨h, mem_univ _⟩) z.2))
    exact ⟨|Γ|, abs_nonneg Γ, fun z => (by simpa using hΓ z : |g z| ≤ Γ).trans (le_abs_self Γ)⟩
  -- the sequence
  have hfn : ∀ n, AEStronglyMeasurable (fun z : ℝ × M => un n z.1 z.2) ν := fun n =>
    (h.continuous_seq n).1.aestronglyMeasurable
  have hf0 : ∀ n (z : ℝ × M), 0 ≤ un n z.1 z.2 := fun n z => ((h.nonneg z.1 z.2).1 n).1
  have hu0 : ∀ z : ℝ × M, 0 ≤ u z.1 z.2 := fun z => (h.nonneg z.1 z.2).2.1
  set s := tsupport fun z : ℝ × M => χ z.1 z.2
  have hsI : s ⊆ Icc a₁ b₁ ×ˢ univ := closure_minimal
    (fun z hz => ⟨by_contra fun hn => hz (hχ0 z.1 hn z.2), mem_univ _⟩)
    (isClosed_Icc.prod isClosed_univ)
  have hsc : IsCompact s :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) hsI
  obtain ⟨B₀, hB₀⟩ := h.bounded_sq s hsc
    (hsI.trans (prod_mono (Icc_subset_Ioo ha hb) Subset.rfl))
    fun z hz => notMem_tsupport_iff_eventuallyEq.2 (hS z hz)
  have hgo : ∀ {g : ℝ × M → ℝ} {F : ℝ → ℝ} {C : ℝ}, Continuous g →
      (∀ z ∉ s, g z = 0) → 0 ≤ C → ContinuousOn F (Ici 0) →
      (∀ v, 0 ≤ v → |F v| ≤ C * (1 + v * √v)) →
      Tendsto (fun n => ∫ z, g z * F (un n z.1 z.2) ∂ν) atTop
        (𝓝 (∫ z, g z * F (u z.1 z.2) ∂ν)) := by
    intro g F C hg hg0 hC hFc hF
    obtain ⟨Γ, hΓ0, hΓ⟩ := hbd hg fun t ht x => hg0 _ fun hm => ht (hsI hm).1
    refine tendsto_integral_mul_comp (Γ := Γ) (B := Γ * B₀) hC hg.aestronglyMeasurable hΓ hfn
      hf0 hu0 h.tendsto_seq h.integrable_sq ?_ hFc hF
    filter_upwards [hB₀] with n hn
    have hc2 : Continuous fun z : ℝ × M => |g z| * un n z.1 z.2 ^ 2 :=
      hg.abs.mul ((h.continuous_seq n).1.pow 2)
    have hz : ∀ z ∉ s, |g z| * un n z.1 z.2 ^ 2 = 0 := fun z hz => by simp [hg0 z hz]
    have hcs : HasCompactSupport fun z : ℝ × M => |g z| * un n z.1 z.2 ^ 2 :=
      HasCompactSupport.intro hsc hz
    refine ⟨hc2.integrable_of_hasCompactSupport hcs, ?_⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine le_trans (setIntegral_mono_on (hc2.continuousOn.integrableOn_compact hsc)
      ((((h.continuous_seq n).1.pow 2).const_mul Γ).continuousOn.integrableOn_compact hsc)
      (isClosed_tsupport _).measurableSet fun z _ =>
        mul_le_mul_of_nonneg_right (hΓ z) (sq_nonneg _)) ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hn hΓ0
  -- the terms of the estimate
  have hHc : ContinuousOn H (Ici 0) := continuousOn_powerPrimitive hl k
  have hφc : ContinuousOn φ (Ici 0) := continuousOn_powerWeight hl k
  have hH0 : ∀ v, 0 ≤ v → 0 ≤ H v := fun v hv => powerPrimitive_nonneg hl hv
  have hHle : ∀ v, 0 ≤ v → H v ≤ l ^ k * v := fun v hv =>
    (powerPrimitive_le hl hv).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (powerWeight_le hl hv) hv)
  have hlk : (0 : ℝ) ≤ l ^ k := by positivity
  have hgrow : ∀ v : ℝ, 0 ≤ v → v ≤ 1 + v * √v := fun v hv => by
    rcases le_total v 1 with h1 | h1
    · nlinarith [sqrt_nonneg v]
    · nlinarith [one_le_sqrt.2 h1]
  set P : ℕ → ℝ := fun n => limitFactor CS C₀ * ((∫ z, E z * H (un n z.1 z.2) ∂ν) +
      ∫ z, χ z.1 z.2 ^ 2 * (φ (un n z.1 z.2) * Wn n z.1 z.2) ∂ν) +
    potentialFactor CS C₀ * ∫ z, χ z.1 z.2 ^ 2 * (√(un n z.1 z.2) * H (un n z.1 z.2)) ∂ν
    with hP
  have hχs : ∀ z ∉ s, χ z.1 z.2 = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (f := fun z : ℝ × M => χ z.1 z.2) hz
  have hEs : ∀ z ∉ s, E z = 0 := fun z hz => by
    have hev : ∀ᶠ z' : ℝ × M in 𝓝 z, χ z'.1 z'.2 = 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    have h1 : (fun t => χ t z.2) =ᶠ[𝓝 z.1] fun _ => 0 :=
      (continuous_id.prodMk continuous_const).tendsto z.1 hev
    have h2 : χ z.1 =ᶠ[𝓝 z.2] fun _ => (0 : ℝ) :=
      (continuous_const.prodMk continuous_id).tendsto z.2 hev
    have h3 : ∀ i, frameDeriv e.toFun i (χ z.1) z.2 = 0 := fun i => by
      rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
      rfl
    simp [E, cylinderGradSq, h1.deriv_eq, h3, hχs z hz]
  have hlimP : Tendsto P atTop (𝓝 (limitFactor CS C₀ * ((∫ z, E z * H (u z.1 z.2) ∂ν) +
      ∫ z, χ z.1 z.2 ^ 2 * (φ (u z.1 z.2) * W z.1 z.2) ∂ν) +
    potentialFactor CS C₀ *
      ∫ z, χ z.1 z.2 ^ 2 * (√(u z.1 z.2) * H (u z.1 z.2)) ∂ν)) := by
    refine ((Tendsto.add ?_ ?_).const_mul _).add (Tendsto.const_mul _ ?_)
    · exact hgo hEc hEs hlk hHc fun v hv => by
        rw [abs_of_nonneg (hH0 v hv)]
        exact (hHle v hv).trans (mul_le_mul_of_nonneg_left (hgrow v hv) hlk)
    · obtain ⟨Γ, hΓ0, hΓ⟩ := hbd (hχc.pow 2) fun t ht x => by simp [hχ0 t ht x]
      have hz : ∀ w : ℝ × M → ℝ,
          ∫ z in s, χ z.1 z.2 ^ 2 * w z ∂ν = ∫ z, χ z.1 z.2 ^ 2 * w z ∂ν := fun w =>
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hχs z hz]
      rw [← hz fun z => φ (u z.1 z.2) * W z.1 z.2]
      simp_rw [← hz fun z => φ (un _ z.1 z.2) * Wn _ z.1 z.2]
      refine tendsto_integral_mul_comp_mul (ν := ν.restrict s) hΓ0
        (hχc.pow 2).aestronglyMeasurable hΓ (fun n => (hfn n).restrict) hf0 hu0
        (ae_restrict_of_ae h.tendsto_seq) h.integrable_error.restrict
        (fun n => Integrable.restrict ?_)
        (h.tendsto_error s hsc (hsI.trans (prod_mono (Icc_subset_Ioo ha hb) Subset.rfl))
          fun z hz => notMem_tsupport_iff_eventuallyEq.2 (hS z hz)) hφc
        fun v hv => (abs_of_nonneg (powerWeight_nonneg hl hv)).trans_le (powerWeight_le hl hv)
      refine ((integrable_const (sSup ((fun z : ℝ × M => |Wn n z.1 z.2|) ''
        (Icc a b ×ˢ univ)))).mono' (h.continuous_seq n).2.aestronglyMeasurable ?_)
      have hmem : ∀ᵐ z : ℝ × M ∂ν, z.1 ∈ Ioo a b := by
        have := isLocallyFiniteMeasure_frameVolume e.isFrame
        exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hmem] with z hz
      exact le_csSup ((isCompact_Icc.prod isCompact_univ).bddAbove_image
        (h.continuous_seq n).2.abs.continuousOn)
          ⟨z, ⟨Ioo_subset_Icc_self hz, mem_univ _⟩, rfl⟩
    · refine hgo (F := fun v => √v * H v) (hχc.pow 2) (fun z hz => by simp [hχs z hz]) hlk
        (continuous_sqrt.continuousOn.mul hHc) fun v hv => ?_
      rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg v) (hH0 v hv))]
      calc √v * H v ≤ √v * (l ^ k * v) := mul_le_mul_of_nonneg_left (hHle v hv) (sqrt_nonneg v)
        _ = l ^ k * (v * √v) := by ring
        _ ≤ l ^ k * (1 + v * √v) := by gcongr; linarith
  have hseq : ∀ n, √(∫ z, χ z.1 z.2 ^ 4 * H (un n z.1 z.2) ^ 2 ∂ν) ≤ P n := by
    intro n
    obtain ⟨a', b', p, G, θ, q, hd⟩ := h.subsolution n k l hl χ hχ a₁ b₁ ha hb hχ0
    have hY := hd.half_integral_le_cubic hC₀
    have hX := hd.sqrt_integral_le hC₀ hCS0 hCS
    obtain ⟨hh, -, -, -, -, hGc, hWc, -⟩ := hd.regular
    have hhc : Continuous fun z : ℝ × M => H (un n z.1 z.2) := hh.continuous
    have huc := (h.continuous_seq n).1
    have hfc : Continuous fun z : ℝ × M => φ (un n z.1 z.2) * Wn n z.1 z.2 := hWc
    have hR : ∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
        ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * H (un n t x) +
          χ t x ^ 2 * (φ (un n t x) * Wn n t x) ∂frameVolume e.toFun =
        (∫ z, E z * H (un n z.1 z.2) ∂ν) +
          ∫ z, χ z.1 z.2 ^ 2 * (φ (un n z.1 z.2) * Wn n z.1 z.2) ∂ν := by
      have hEh' : Continuous fun z : ℝ × M => (χ z.1 z.2 ^ 2 + deriv (fun s => χ s z.2) z.1 ^ 2 +
          ∑ i, frameDeriv e.toFun i (χ z.1) z.2 ^ 2) * H (un n z.1 z.2) :=
        Continuous.mul (by fun_prop) hhc
      have hWh : Continuous fun z : ℝ × M =>
          χ z.1 z.2 ^ 2 * (φ (un n z.1 z.2) * Wn n z.1 z.2) := (hχc.pow 2).mul hfc
      rw [integral_slices_add (F := fun t x => (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
          ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * H (un n t x))
          (G := fun t x => χ t x ^ 2 * (φ (un n t x) * Wn n t x)) hEh' hWh
          (a := a₁) (b := b₁)
          (fun t ht x => by simp [hχ0 t ht x, timeDeriv_eq_zero_of_notMem hχ0 ht x,
            show χ t = fun _ => (0 : ℝ) from funext (hχ0 t ht), frameDeriv_fun_const])
          (fun t ht x => by simp [hχ0 t ht x]),
        integral_slices_eq_integral_slab hEh' ha hb
          (fun t ht x => by simp [hχ0 t ht x, timeDeriv_eq_zero_of_notMem hχ0 ht x,
            show χ t = fun _ => (0 : ℝ) from funext (hχ0 t ht), frameDeriv_fun_const]),
        integral_slices_eq_integral_slab hWh ha hb fun t ht x => by simp [hχ0 t ht x]]
      simp [E, cylinderGradSq, add_assoc, ν]
    rw [hR, integral_slices_eq_integral_slab ((hχc.pow 4).mul (hhc.pow 2)) ha hb
      fun t ht x => by simp [hχ0 t ht x]] at hX
    rw [hR, integral_slices_eq_integral_slab (F := fun t x => χ t x ^ 2 *
      (√(un n t x) * H (un n t x))) ((hχc.pow 2).mul (huc.sqrt.mul hhc)) ha hb
      fun t ht x => by simp [hχ0 t ht x]] at hY
    set R := (∫ z, E z * H (un n z.1 z.2) ∂ν) +
      ∫ z, χ z.1 z.2 ^ 2 * (φ (un n z.1 z.2) * Wn n z.1 z.2) ∂ν
    set Q := ∫ z, χ z.1 z.2 ^ 2 * (√(un n z.1 z.2) * H (un n z.1 z.2)) ∂ν
    refine hX.trans ?_
    simp only [hP, limitFactor, potentialFactor]
    nlinarith [mul_le_mul_of_nonneg_left hY (mul_nonneg (sqrt_nonneg CS) hC₀)]
  have hP0 : ∀ n, 0 ≤ P n := fun n => (sqrt_nonneg _).trans (hseq n)
  set r := limitFactor CS C₀ * ((∫ z, E z * H (u z.1 z.2) ∂ν) +
      ∫ z, χ z.1 z.2 ^ 2 * (φ (u z.1 z.2) * W z.1 z.2) ∂ν) +
    potentialFactor CS C₀ * ∫ z, χ z.1 z.2 ^ 2 * (√(u z.1 z.2) * H (u z.1 z.2)) ∂ν
  have hr0 : 0 ≤ r := ge_of_tendsto' hlimP hP0
  have hu : AEStronglyMeasurable (fun z : ℝ × M => u z.1 z.2) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop hfn h.tendsto_seq
  have hHm : AEStronglyMeasurable (fun z : ℝ × M => H (u z.1 z.2)) ν :=
    ((hHc.comp_continuous (continuous_id.max continuous_const) fun v => le_max_right v 0
      ).comp_aestronglyMeasurable hu).congr (Eventually.of_forall fun z => by
        simp [max_eq_left (hu0 z)])
  obtain ⟨Γ, hΓ0, hΓ⟩ := hbd (hχc.pow 4) fun t ht x => by simp [hχ0 t ht x]
  have htr : ∀ N : ℕ, ∫ z, χ z.1 z.2 ^ 4 * min (H (u z.1 z.2)) N ^ 2 ∂ν ≤ r ^ 2 := by
    intro N
    have hN : ∀ v : ℝ, 0 ≤ v → |min (H v) (N : ℝ) ^ 2| ≤ (N : ℝ) ^ 2 * (1 + v * √v) := by
      intro v hv
      rw [abs_pow, abs_of_nonneg (le_min (hH0 v hv) N.cast_nonneg)]
      refine (pow_le_pow_left₀ (le_min (hH0 v hv) N.cast_nonneg) (min_le_right _ _) 2).trans ?_
      exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
    refine le_of_tendsto_of_tendsto' (hgo (F := fun v => min (H v) (N : ℝ) ^ 2) (hχc.pow 4)
      (fun z hz => by simp [hχs z hz]) (sq_nonneg _) ((hHc.inf continuousOn_const).pow 2) hN)
      (hlimP.pow 2) fun n => ?_
    obtain ⟨a', b', p, G, θ, q, hd⟩ := h.subsolution n k l hl χ hχ a₁ b₁ ha hb hχ0
    have hhc : Continuous fun z : ℝ × M => H (un n z.1 z.2) := hd.regular.1.continuous
    have hX0 : 0 ≤ ∫ z, χ z.1 z.2 ^ 4 * H (un n z.1 z.2) ^ 2 ∂ν :=
      integral_nonneg fun z => by positivity
    refine le_trans ?_ ((sq_sqrt hX0).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) (hseq n) 2))
    have hcs : ∀ {g : ℝ × M → ℝ}, Continuous g →
        Integrable (fun z => χ z.1 z.2 ^ 4 * g z) ν := fun hg =>
      ((hχc.pow 4).mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hsc fun z hz => by simp [hχs z hz])
    refine integral_mono (hcs ((hhc.min continuous_const).pow 2)) (hcs (hhc.pow 2)) fun z => ?_
    dsimp only
    gcongr
    · exact le_min (hH0 _ (hf0 n z)) N.cast_nonneg
    · exact min_le_left _ _
  rw [sqrt_le_left hr0]
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun z => Γ * ((l ^ k) ^ 2 * u z.1 z.2 ^ 2)) (fun N : ℕ =>
      (hχc.pow 4).aestronglyMeasurable.mul ((hHm.inf aestronglyMeasurable_const).pow 2))
    ((h.integrable_sq.const_mul _).const_mul _)
    (fun N => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)) htr
  · simp only [Pi.mul_apply, Pi.pow_apply, Pi.inf_apply]
    rw [norm_eq_abs, abs_mul, ← mul_pow, abs_pow (H (u z.1 z.2) ⊓ (N : ℝ)), sq_abs]
    gcongr
    · exact hΓ z
    · exact le_min (hH0 _ (hu0 z)) N.cast_nonneg
    · exact (min_le_left _ _).trans (hHle _ (hu0 z))
  · refine tendsto_const_nhds.mul (Tendsto.pow ?_ 2)
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈H (u z.1 z.2)⌉₊).mono fun N hN =>
      (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))).symm)

/-- **The points are removed**: the estimate with a cut-off in time alone. -/
theorem sqrt_integral_le_of_time (h : IsVelocityLimit e c m a b K S un Wn u W) {CS : ℝ}
    (hCS0 : 0 ≤ CS) (hCS : ∀ (f : ℝ → M → ℝ) (a b : ℝ), IsSmoothFamily f →
      (∀ t ∉ Icc a b, ∀ x, f t x = 0) → ∫ t, ∫ x, f t x ^ 4 ∂frameVolume e.toFun ≤
        CS * (∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
          ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂frameVolume e.toFun) ^ 2)
    (k : ℕ) {l : ℝ} (hl : 0 < l) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ1 : ∀ t, ζ t ∈ Icc (0 : ℝ) 1) {a₁ b₁ : ℝ} (ha : a < a₁) (hb : b₁ < b)
    (hζ0 : ∀ t ∉ Icc a₁ b₁, ζ t = 0) :
    √(∫ z, ζ z.1 ^ 4 * powerPrimitive l k (u z.1 z.2) ^ 2 ∂slabMeasure e a b) ≤
      limitFactor CS (c * (k + 1) ^ m) * ((∫ z, (ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2) *
          powerPrimitive l k (u z.1 z.2) ∂slabMeasure e a b) +
        ∫ z, ζ z.1 ^ 2 * (powerWeight l k (u z.1 z.2) * W z.1 z.2) ∂slabMeasure e a b) +
      potentialFactor CS (c * (k + 1) ^ m) *
        ∫ z, ζ z.1 ^ 2 * (√(u z.1 z.2) * powerPrimitive l k (u z.1 z.2))
          ∂slabMeasure e a b := by
  have := isFiniteMeasure_slabMeasure e a b
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨hc, -⟩ := h.nonneg_const
  have hC₀ : 0 ≤ c * (k + 1) ^ m := by positivity
  have hLF : 0 ≤ limitFactor CS (c * (k + 1) ^ m) := by unfold limitFactor; positivity
  have hPF : 0 ≤ potentialFactor CS (c * (k + 1) ^ m) := by unfold potentialFactor; positivity
  set ν := slabMeasure e a b
  set H := powerPrimitive l k
  set φ := powerWeight l k
  have hu0 : ∀ z : ℝ × M, 0 ≤ u z.1 z.2 := fun z => (h.nonneg z.1 z.2).2.1
  have hW0 : ∀ z : ℝ × M, 0 ≤ W z.1 z.2 := fun z => (h.nonneg z.1 z.2).2.2
  have hH0 : ∀ z : ℝ × M, 0 ≤ H (u z.1 z.2) := fun z => powerPrimitive_nonneg hl (hu0 z)
  have hHle : ∀ z : ℝ × M, H (u z.1 z.2) ≤ l ^ k * u z.1 z.2 := fun z =>
    (powerPrimitive_le hl (hu0 z)).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (powerWeight_le hl (hu0 z)) (hu0 z))
  have hlk : (0 : ℝ) ≤ l ^ k := by positivity
  have hu : AEStronglyMeasurable (fun z : ℝ × M => u z.1 z.2) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (h.continuous_seq n).1.aestronglyMeasurable) h.tendsto_seq
  have hcomp : ∀ {F : ℝ → ℝ}, ContinuousOn F (Ici 0) →
      AEStronglyMeasurable (fun z : ℝ × M => F (u z.1 z.2)) ν := fun hF =>
    ((hF.comp_continuous (continuous_id.max continuous_const) fun v => le_max_right v 0
      ).comp_aestronglyMeasurable hu).congr (Eventually.of_forall fun z => by
        simp [max_eq_left (hu0 z)])
  have hHm := hcomp (continuousOn_powerPrimitive hl k)
  -- the integrals against bounded factors
  have hUi : Integrable (fun z : ℝ × M => 1 + u z.1 z.2 ^ 2) ν :=
    (integrable_const 1).add h.integrable_sq
  have hle1 : ∀ z : ℝ × M, u z.1 z.2 ≤ 1 + u z.1 z.2 ^ 2 := fun z => by
    nlinarith [sq_nonneg (u z.1 z.2 - 1)]
  have hbH : ∀ {g : ℝ × M → ℝ}, AEStronglyMeasurable g ν → (∃ Γ, ∀ z, |g z| ≤ Γ) →
      Integrable (fun z => g z * H (u z.1 z.2)) ν := fun hg ⟨Γ, hΓ⟩ =>
    ((hUi.const_mul (l ^ k)).mono' hHm (Eventually.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (hH0 z)]
      exact (hHle z).trans (mul_le_mul_of_nonneg_left (hle1 z) hlk))).bdd_mul (c := Γ) hg
        (Eventually.of_forall fun z => by simpa using hΓ z)
  have hH2 : Integrable (fun z : ℝ × M => H (u z.1 z.2) ^ 2) ν :=
    (h.integrable_sq.const_mul ((l ^ k) ^ 2)).mono' (hHm.pow 2)
      (Eventually.of_forall fun z => by
        rw [norm_pow, norm_eq_abs, sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (hH0 z) (hHle z) 2)
  have hbW : ∀ {g : ℝ × M → ℝ}, AEStronglyMeasurable g ν → (∃ Γ, ∀ z, |g z| ≤ Γ) →
      Integrable (fun z => g z * (φ (u z.1 z.2) * W z.1 z.2)) ν := fun hg ⟨Γ, hΓ⟩ =>
    ((h.integrable_error.bdd_mul (c := l ^ k) (hcomp (continuousOn_powerWeight hl k))
      (Eventually.of_forall fun z => by
        rw [norm_eq_abs, abs_of_nonneg (powerWeight_nonneg hl (hu0 z))]
        exact powerWeight_le hl (hu0 z)))).bdd_mul (c := Γ) hg
        (Eventually.of_forall fun z => by simpa using hΓ z)
  have hbQ : ∀ {g : ℝ × M → ℝ}, AEStronglyMeasurable g ν → (∃ Γ, ∀ z, |g z| ≤ Γ) →
      Integrable (fun z => g z * (√(u z.1 z.2) * H (u z.1 z.2))) ν := fun hg ⟨Γ, hΓ⟩ =>
    ((hUi.const_mul (l ^ k)).mono' ((continuous_sqrt.comp_aestronglyMeasurable hu).mul hHm)
      (Eventually.of_forall fun z => by
        rw [Pi.mul_apply, norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (hH0 z))]
        refine (mul_le_mul_of_nonneg_left (hHle z) (sqrt_nonneg _)).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hlk
        nlinarith [mul_self_sqrt (hu0 z), sqrt_nonneg (u z.1 z.2),
          mul_nonneg (hu0 z) (sq_nonneg (√(u z.1 z.2) - 1)),
          sq_nonneg (√(u z.1 z.2) - 1)])).bdd_mul (c := Γ) hg
        (Eventually.of_forall fun z => by simpa using hΓ z)
  have hζc : Continuous fun z : ℝ × M => ζ z.1 := hζ.continuous.comp continuous_fst
  have hζdc : Continuous fun z : ℝ × M => deriv ζ z.1 :=
    (hζ.continuous_deriv (by simp)).comp continuous_fst
  obtain ⟨Z, hZ⟩ := (hζ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun t ht => by
      have : ζ =ᶠ[𝓝 t] fun _ => 0 :=
        eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => hζ0 s hs
      rw [this.deriv_eq, deriv_const])
  have hζsq : ∀ z : ℝ × M, ζ z.1 ^ 2 ≤ 1 := fun z => pow_le_one₀ (hζ1 z.1).1 (hζ1 z.1).2
  -- the cut-offs at the points
  choose η hηs hη1 hηS hηo hηi using fun j : ℕ => exists_pointCutoff e S
    (U := {z : ℝ × M | ∃ q ∈ S, |z.1 - q.1| < 1 / (j + 1 : ℝ)})
    (fun q hq => mem_of_superset
      ((isOpen_lt (f := fun z : ℝ × M => |z.1 - q.1|) (g := fun _ => 1 / (j + 1 : ℝ))
        (by fun_prop) continuous_const).mem_nhds
          (show |q.1 - q.1| < 1 / (j + 1 : ℝ) by simp; positivity))
      fun z hz => ⟨q, hq, hz⟩)
    (show (0 : ℝ) < 1 / (j + 1) ^ 2 by positivity)
  set r₀ := limitFactor CS (c * (k + 1) ^ m) * ((∫ z, (ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2) *
      H (u z.1 z.2) ∂ν) + ∫ z, ζ z.1 ^ 2 * (φ (u z.1 z.2) * W z.1 z.2) ∂ν) +
    potentialFactor CS (c * (k + 1) ^ m) *
      ∫ z, ζ z.1 ^ 2 * (√(u z.1 z.2) * H (u z.1 z.2)) ∂ν
  have hj : ∀ j : ℕ, √(∫ z, η j z.1 z.2 ^ 4 * (ζ z.1 ^ 4 * H (u z.1 z.2) ^ 2) ∂ν) ≤
      r₀ + limitFactor CS (c * (k + 1) ^ m) *
        ((1 + ∫ z, H (u z.1 z.2) ^ 2 ∂ν) / (j + 1)) := by
    intro j
    set χ : ℝ → M → ℝ := fun t x => η j t x * ζ t
    have hχ : IsSmoothFamily χ := (hηs j).mul (hζ.contMDiff.comp contMDiff_fst)
    have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχ.continuous
    have hηc : Continuous fun z : ℝ × M => η j z.1 z.2 := (hηs j).continuous
    have hgr : Continuous fun z : ℝ × M => cylinderGradSq e (η j) z.1 z.2 := by
      have h1 : Continuous fun z : ℝ × M => deriv (fun s => η j s z.2) z.1 :=
        (contMDiff_timeDeriv (hηs j)).continuous
      have h2 : ∀ i, Continuous fun z : ℝ × M => frameDeriv e.toFun i (η j z.1) z.2 :=
        fun i => (contMDiff_deriv_family e (hηs j) i).continuous
      simp only [cylinderGradSq]
      fun_prop
    have hχb : ∀ z : ℝ × M, χ z.1 z.2 ^ 2 ≤ ζ z.1 ^ 2 := fun z => by
      simp only [χ, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (hη1 j z.1 z.2).1 (hη1 j z.1 z.2).2)
    have hgχ : ∀ z : ℝ × M, cylinderGradSq e χ z.1 z.2 ≤
        2 * (ζ z.1 ^ 2 * cylinderGradSq e (η j) z.1 z.2) + 2 * deriv ζ z.1 ^ 2 := by
      rintro ⟨t, x⟩
      have ht : deriv (fun s => χ s x) t =
          deriv (fun s => η j s x) t * ζ t + η j t x * deriv ζ t :=
        deriv_fun_mul ((contDiff_time (hηs j) x).differentiable (by simp) t)
          ((hζ.differentiable (by simp)) t)
      have hi : ∀ i, frameDeriv e.toFun i (χ t) x = frameDeriv e.toFun i (η j t) x * ζ t := by
        intro i
        simp only [χ]
        rw [frameDeriv_fun_mul e.toFun i
          ((contMDiff_slice (hηs j) t x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
          frameDeriv_fun_const]
        ring
      simp only [cylinderGradSq, ht, hi, mul_pow, ← Finset.sum_mul]
      have h0 : η j t x ^ 2 * deriv ζ t ^ 2 ≤ deriv ζ t ^ 2 := mul_le_of_le_one_left
        (sq_nonneg _) (pow_le_one₀ (hη1 j t x).1 (hη1 j t x).2)
      have h1 : 0 ≤ (∑ i, frameDeriv e.toFun i (η j t) x ^ 2) * ζ t ^ 2 := by positivity
      nlinarith [sq_nonneg (deriv (fun s => η j s x) t * ζ t - η j t x * deriv ζ t)]
    have hE0 : ∀ z : ℝ × M, 0 ≤ cylinderGradSq e (η j) z.1 z.2 := fun z => by
      unfold cylinderGradSq; positivity
    -- the gradient of the cut-off at the points
    have hg2 : ∫⁻ z, ENNReal.ofReal (cylinderGradSq e (η j) z.1 z.2 ^ 2) ∂ν ≤
        ENNReal.ofReal (1 / (j + 1) ^ 2) := by
      refine le_trans (lintegral_mono' ?_ le_rfl) (hηi j)
      simp only [ν, slabMeasure]
      conv_lhs => rw [← Measure.restrict_univ (μ := frameVolume e.toFun), Measure.prod_restrict]
      exact Measure.restrict_le_self
    have hgi : Integrable (fun z : ℝ × M => cylinderGradSq e (η j) z.1 z.2 ^ 2) ν :=
      ⟨(hgr.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun z => sq_nonneg _)).2 (hg2.trans_lt ENNReal.ofReal_lt_top)⟩
    have hgb : ∫ z, cylinderGradSq e (η j) z.1 z.2 ^ 2 ∂ν ≤ 1 / (j + 1) ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
        (hgr.pow 2).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg2
    have hgH : Integrable (fun z => cylinderGradSq e (η j) z.1 z.2 * H (u z.1 z.2)) ν :=
      (hgi.add hH2).mono' (hgr.aestronglyMeasurable.mul hHm) (Eventually.of_forall fun z => by
        rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (hE0 z) (hH0 z))]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (cylinderGradSq e (η j) z.1 z.2 - H (u z.1 z.2)),
          mul_nonneg (hE0 z) (hH0 z)])
    have hgle : ∫ z, 2 * (cylinderGradSq e (η j) z.1 z.2 * H (u z.1 z.2)) ∂ν ≤
        (1 + ∫ z, H (u z.1 z.2) ^ 2 ∂ν) / (j + 1) := by
      have hJ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc ∫ z, 2 * (cylinderGradSq e (η j) z.1 z.2 * H (u z.1 z.2)) ∂ν
          ≤ ∫ z, ((j : ℝ) + 1) * cylinderGradSq e (η j) z.1 z.2 ^ 2 +
              1 / ((j : ℝ) + 1) * H (u z.1 z.2) ^ 2 ∂ν := by
            refine integral_mono (hgH.const_mul 2)
              ((hgi.const_mul _).add (hH2.const_mul _)) fun z => ?_
            have h0 : 0 ≤ (((j : ℝ) + 1) * cylinderGradSq e (η j) z.1 z.2 - H (u z.1 z.2)) ^ 2 /
                ((j : ℝ) + 1) := by positivity
            have h1 : (((j : ℝ) + 1) * cylinderGradSq e (η j) z.1 z.2 - H (u z.1 z.2)) ^ 2 /
                ((j : ℝ) + 1) = ((j : ℝ) + 1) * cylinderGradSq e (η j) z.1 z.2 ^ 2 +
                  1 / ((j : ℝ) + 1) * H (u z.1 z.2) ^ 2 -
                    2 * (cylinderGradSq e (η j) z.1 z.2 * H (u z.1 z.2)) := by
              field_simp
              ring
            linarith
        _ ≤ _ := by
            rw [integral_add (hgi.const_mul _) (hH2.const_mul _), integral_const_mul,
              integral_const_mul, add_div, one_div_mul_eq_div]
            gcongr
            calc ((j : ℝ) + 1) * ∫ z, cylinderGradSq e (η j) z.1 z.2 ^ 2 ∂ν
                ≤ ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1) ^ 2) := by gcongr
              _ = 1 / ((j : ℝ) + 1) := by field_simp
    rw [show ∫ z, η j z.1 z.2 ^ 4 * (ζ z.1 ^ 4 * H (u z.1 z.2) ^ 2) ∂ν =
        ∫ z, χ z.1 z.2 ^ 4 * H (u z.1 z.2) ^ 2 ∂ν from
      integral_congr_ae (Eventually.of_forall fun z => by simp only [χ]; ring)]
    refine (h.sqrt_integral_le_of_avoid hCS0 hCS k hl hχ ha hb
      (fun t ht x => by simp [χ, hζ0 t ht])
      fun q hq => (hηS j q hq).mono fun z hz => by simp [χ, hz]).trans ?_
    have hχ4 : ∃ Γ, ∀ z : ℝ × M, |χ z.1 z.2 ^ 2| ≤ Γ :=
      ⟨1, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact (hχb z).trans (hζsq z)⟩
    have hζ2 : ∃ Γ, ∀ z : ℝ × M, |ζ z.1 ^ 2| ≤ Γ :=
      ⟨1, fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact hζsq z⟩
    have hζd : ∃ Γ, ∀ z : ℝ × M, |ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2| ≤ Γ :=
      ⟨1 + 2 * Z ^ 2, fun z => by
        rw [abs_of_nonneg (by positivity)]
        have hd : deriv ζ z.1 ^ 2 ≤ Z ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hZ z.1) 2
        linarith [hζsq z]⟩
    have iB : Integrable (fun z => (ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2) * H (u z.1 z.2)) ν :=
      hbH ((hζc.pow 2).add ((hζdc.pow 2).const_mul 2)).aestronglyMeasurable hζd
    have hint : ∫ z, (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * H (u z.1 z.2) ∂ν ≤
        (∫ z, (ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2) * H (u z.1 z.2) ∂ν) +
          (1 + ∫ z, H (u z.1 z.2) ^ 2 ∂ν) / (j + 1) := by
      refine le_trans ?_ ((add_le_add le_rfl hgle))
      rw [← integral_add iB (hgH.const_mul 2)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
        (iB.add (hgH.const_mul 2)) (Eventually.of_forall fun z => ?_)
      · simp only [cylinderGradSq, Pi.zero_apply]
        exact mul_nonneg (by positivity) (hH0 z)
      · calc (χ z.1 z.2 ^ 2 + cylinderGradSq e χ z.1 z.2) * H (u z.1 z.2)
            ≤ (ζ z.1 ^ 2 + (2 * (1 * cylinderGradSq e (η j) z.1 z.2) + 2 * deriv ζ z.1 ^ 2)) *
                H (u z.1 z.2) := by
              refine mul_le_mul_of_nonneg_right (add_le_add (hχb z) ((hgχ z).trans ?_)) (hH0 z)
              gcongr
              · exact hE0 z
              · exact hζsq z
          _ = _ := by ring
    have hWle : ∫ z, χ z.1 z.2 ^ 2 * (φ (u z.1 z.2) * W z.1 z.2) ∂ν ≤
        ∫ z, ζ z.1 ^ 2 * (φ (u z.1 z.2) * W z.1 z.2) ∂ν :=
      integral_mono (hbW (hχc.pow 2).aestronglyMeasurable hχ4)
        (hbW (hζc.pow 2).aestronglyMeasurable hζ2) fun z => mul_le_mul_of_nonneg_right (hχb z)
          (mul_nonneg (powerWeight_nonneg hl (hu0 z)) (hW0 z))
    have hQle : ∫ z, χ z.1 z.2 ^ 2 * (√(u z.1 z.2) * H (u z.1 z.2)) ∂ν ≤
        ∫ z, ζ z.1 ^ 2 * (√(u z.1 z.2) * H (u z.1 z.2)) ∂ν :=
      integral_mono (hbQ (hχc.pow 2).aestronglyMeasurable hχ4)
        (hbQ (hζc.pow 2).aestronglyMeasurable hζ2) fun z => mul_le_mul_of_nonneg_right (hχb z)
          (mul_nonneg (sqrt_nonneg _) (hH0 z))
    simp only [r₀]
    nlinarith [mul_le_mul_of_nonneg_left hint hLF, mul_le_mul_of_nonneg_left hWle hLF,
      mul_le_mul_of_nonneg_left hQle hPF]
  have hnull : ∀ᵐ z : ℝ × M ∂ν, ∀ q ∈ S, z.1 ≠ q.1 := by
    refine (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo a b))
      (ν := frameVolume e.toFun)).ae (p := fun t => ∀ q ∈ S, t ≠ q.1) ?_
    refine (eventually_all_finset S).2 fun q _ => ?_
    exact ae_restrict_of_ae ((Set.finite_singleton q.1).measure_zero volume |> fun h0 =>
      measure_eq_zero_iff_ae_notMem.1 h0)
  have hlimX : Tendsto (fun j : ℕ => √(∫ z, η j z.1 z.2 ^ 4 * (ζ z.1 ^ 4 * H (u z.1 z.2) ^ 2)
      ∂ν)) atTop (𝓝 √(∫ z, ζ z.1 ^ 4 * H (u z.1 z.2) ^ 2 ∂ν)) := by
    refine (continuous_sqrt.tendsto _).comp (tendsto_integral_of_dominated_convergence
      (fun z => H (u z.1 z.2) ^ 2) (fun j => ?_) hH2
      (fun j => Eventually.of_forall fun z => ?_) ?_)
    · exact (((hηs j).continuous.pow 4).aestronglyMeasurable.mul
        ((hζc.pow 4).aestronglyMeasurable.mul (hHm.pow 2)))
    · rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_of_le_one_left (sq_nonneg _) (mul_le_one₀
        (pow_le_one₀ (hη1 j z.1 z.2).1 (hη1 j z.1 z.2).2) (by positivity)
        (pow_le_one₀ (hζ1 z.1).1 (hζ1 z.1).2))
    · filter_upwards [hnull] with z hz
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ j : ℕ in atTop, ∀ q ∈ S, 1 / (j + 1 : ℝ) ≤ |z.1 - q.1| :=
        (eventually_all_finset S).2 fun q hq => by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (ge_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hz q hq))))
          exact this
      filter_upwards [this] with j hj'
      rw [hηo j z.1 z.2 fun ⟨q, hq, hlt⟩ => absurd hlt (not_lt.2 (hj' q hq))]
      ring
  refine le_of_tendsto_of_tendsto' hlimX ?_ hj
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (limitFactor CS (c * (k + 1) ^ m) * (1 + ∫ z, H (u z.1 z.2) ^ 2 ∂ν))).const_add r₀ |>.congr
      fun j => by ring

omit [T2Space M] in
/-- The powers of the error are in mean on a set of times with those of the limit. -/
theorem integrableOn_error_pow (h : IsVelocityLimit e c m a b K S un Wn u W) (k : ℕ) {J : Set ℝ}
    (hi : IntegrableOn (fun z => max (u z.1 z.2) 1 ^ (k + 1)) (J ×ˢ univ) (slabMeasure e a b)) :
    IntegrableOn (fun z => W z.1 z.2 ^ (k + 1)) (J ×ˢ univ) (slabMeasure e a b) ∧
      ∫ z in J ×ˢ univ, W z.1 z.2 ^ (k + 1) ∂slabMeasure e a b ≤
        K ^ (k + 1) * ∫ z in J ×ˢ univ, max (u z.1 z.2) 1 ^ (k + 1) ∂slabMeasure e a b := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨-, hK⟩ := h.nonneg_const
  unfold IntegrableOn at hi ⊢
  set ν := (slabMeasure e a b).restrict (J ×ˢ univ) with hν
  have hWm : AEStronglyMeasurable (fun z : ℝ × M => W z.1 z.2 ^ (k + 1)) ν :=
    (h.integrable_error.aestronglyMeasurable.pow _).restrict
  have hW0 : ∀ᵐ z ∂ν, 0 ≤ W z.1 z.2 ^ (k + 1) :=
    Eventually.of_forall fun z => pow_nonneg (h.nonneg z.1 z.2).2.2 _
  have hu0 : ∀ᵐ z ∂ν, 0 ≤ max (u z.1 z.2) 1 ^ (k + 1) :=
    Eventually.of_forall fun z => pow_nonneg (le_max_of_le_right zero_le_one) _
  have hle : ∫⁻ z, ENNReal.ofReal (W z.1 z.2 ^ (k + 1)) ∂ν ≤
      ENNReal.ofReal (K ^ (k + 1) * ∫ z, max (u z.1 z.2) 1 ^ (k + 1) ∂ν) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hK _), ofReal_integral_eq_lintegral_ofReal hi hu0, hν,
      slabMeasure_restrict,
      lintegral_prod _ (by rw [← slabMeasure_restrict]; exact hWm.aemeasurable.ennreal_ofReal),
      lintegral_prod _ (by
        rw [← slabMeasure_restrict]; exact hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (ae_restrict_of_ae (h.slice_error k))
  refine ⟨⟨hWm, (hasFiniteIntegral_iff_ofReal hW0).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hW0 hWm]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (pow_nonneg hK _) (integral_nonneg_of_ae hu0)) hle

/-- **The weighted estimate of the limit.**  If a power of `u` is in mean on a set of times, then
so is twice the power against a cut-off supported there, with a bound. -/
theorem integrable_pow_two_mul (h : IsVelocityLimit e c m a b K S un Wn u W) {CS : ℝ}
    (hCS0 : 0 ≤ CS) (hCS : ∀ (f : ℝ → M → ℝ) (a b : ℝ), IsSmoothFamily f →
      (∀ t ∉ Icc a b, ∀ x, f t x = 0) → ∫ t, ∫ x, f t x ^ 4 ∂frameVolume e.toFun ≤
        CS * (∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
          ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂frameVolume e.toFun) ^ 2)
    (k : ℕ) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ1 : ∀ t, ζ t ∈ Icc (0 : ℝ) 1) {a₁ b₁ Z : ℝ}
    (ha : a < a₁) (hb : b₁ < b) (hζ0 : ∀ t ∉ Icc a₁ b₁, ζ t = 0) (hZ : ∀ t, |deriv ζ t| ≤ Z)
    (hi : IntegrableOn (fun z => u z.1 z.2 ^ (k + 1)) (Icc a₁ b₁ ×ˢ univ) (slabMeasure e a b)) :
    Integrable (fun z => ζ z.1 ^ 4 * u z.1 z.2 ^ (2 * (k + 1))) (slabMeasure e a b) ∧
      ∫ z, ζ z.1 ^ 4 * u z.1 z.2 ^ (2 * (k + 1)) ∂slabMeasure e a b ≤
        ((k + 1) * ((2 * limitFactor CS (c * (k + 1) ^ m) * (1 + 2 * Z ^ 2 + 2 * (K + 1)) +
          4 * potentialFactor CS (c * (k + 1) ^ m) ^ 2 *
            √(∫ z, u z.1 z.2 ^ 2 ∂slabMeasure e a b)) *
          ∫ z in Icc a₁ b₁ ×ˢ univ, max (u z.1 z.2) 1 ^ (k + 1) ∂slabMeasure e a b)) ^ 2 := by
  have := isFiniteMeasure_slabMeasure e a b
  obtain ⟨hc, hK⟩ := h.nonneg_const
  set LF := limitFactor CS (c * (k + 1) ^ m)
  set PF := potentialFactor CS (c * (k + 1) ^ m)
  have hC₀ : 0 ≤ c * (k + 1) ^ m := by positivity
  have hLF : 0 ≤ LF := by simp only [LF, limitFactor]; positivity
  have hPF : 0 ≤ PF := by simp only [PF, potentialFactor]; positivity
  set ν := slabMeasure e a b
  set J : Set (ℝ × M) := Icc a₁ b₁ ×ˢ univ
  set U := ∫ z, u z.1 z.2 ^ 2 ∂ν
  set Zp := ∫ z in J, max (u z.1 z.2) 1 ^ (k + 1) ∂ν
  have hu0 : ∀ z : ℝ × M, 0 ≤ u z.1 z.2 := fun z => (h.nonneg z.1 z.2).2.1
  have hW0 : ∀ z : ℝ × M, 0 ≤ W z.1 z.2 := fun z => (h.nonneg z.1 z.2).2.2
  have hU : 0 ≤ U := integral_nonneg fun z => sq_nonneg _
  have hZp : 0 ≤ Zp := integral_nonneg fun z => pow_nonneg (le_max_of_le_right zero_le_one) _
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0)
  have hJ : MeasurableSet J := measurableSet_Icc.prod MeasurableSet.univ
  set Bd := (2 * LF * (1 + 2 * Z ^ 2 + 2 * (K + 1)) + 4 * PF ^ 2 * √U) * Zp
  have hBd : 0 ≤ Bd := by positivity
  have hu : AEStronglyMeasurable (fun z : ℝ × M => u z.1 z.2) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (h.continuous_seq n).1.aestronglyMeasurable) h.tendsto_seq
  have hζd : ∀ t ∉ Icc a₁ b₁, deriv ζ t = 0 := fun t ht => by
    have : ζ =ᶠ[𝓝 t] fun _ => 0 :=
      eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => hζ0 s hs
    rw [this.deriv_eq, deriv_const]
  have hζsq : ∀ t, ζ t ^ 2 ≤ 1 := fun t => pow_le_one₀ (hζ1 t).1 (hζ1 t).2
  have hζc : Continuous fun z : ℝ × M => ζ z.1 := hζ.continuous.comp continuous_fst
  have hζdc : Continuous fun z : ℝ × M => deriv ζ z.1 :=
    (hζ.continuous_deriv (by simp)).comp continuous_fst
  have hout : ∀ z : ℝ × M, z ∉ J → ζ z.1 = 0 ∧ deriv ζ z.1 = 0 := fun z hz => by
    have : z.1 ∉ Icc a₁ b₁ := fun h1 => hz ⟨h1, mem_univ _⟩
    exact ⟨hζ0 _ this, hζd _ this⟩
  have hmax : ∀ z : ℝ × M, u z.1 z.2 ^ (k + 1) ≤ max (u z.1 z.2) 1 ^ (k + 1) := fun z =>
    pow_le_pow_left₀ (hu0 z) (le_max_left _ _) _
  have hi' : IntegrableOn (fun z => max (u z.1 z.2) 1 ^ (k + 1)) J ν := by
    refine (hi.add (integrable_const 1)).mono'
      ((hu.sup aestronglyMeasurable_const).pow _).restrict (Eventually.of_forall fun z => ?_)
    rw [norm_pow, norm_eq_abs, Pi.add_apply]
    rcases le_total (u z.1 z.2) 1 with h1 | h1
    · simp [max_eq_right h1, hu0 z]
    · simp [max_eq_left h1, abs_of_nonneg (hu0 z)]
  obtain ⟨hWi, hWle⟩ := h.integrableOn_error_pow k hi'
  -- for each height
  have key : ∀ l : ℝ, 0 < l →
      Integrable (fun z => ζ z.1 ^ 4 * powerPrimitive l k (u z.1 z.2) ^ 2) ν ∧
        √(∫ z, ζ z.1 ^ 4 * powerPrimitive l k (u z.1 z.2) ^ 2 ∂ν) ≤ Bd := by
    intro l hl
    have hlk : (0 : ℝ) ≤ l ^ k := by positivity
    set H := fun z : ℝ × M => powerPrimitive l k (u z.1 z.2)
    have hH0 : ∀ z, 0 ≤ H z := fun z => powerPrimitive_nonneg hl (hu0 z)
    have hHle : ∀ z, H z ≤ l ^ k * u z.1 z.2 := fun z =>
      (powerPrimitive_le hl (hu0 z)).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (powerWeight_le hl (hu0 z)) (hu0 z))
    have hHpow : ∀ z, H z ≤ u z.1 z.2 ^ (k + 1) := fun z =>
      (powerPrimitive_le hl (hu0 z)).trans (by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (powerWeight_le_pow hl (hu0 z)) (hu0 z))
    have hcomp : ∀ {F : ℝ → ℝ}, ContinuousOn F (Ici 0) →
        AEStronglyMeasurable (fun z : ℝ × M => F (u z.1 z.2)) ν := fun hF =>
      ((hF.comp_continuous (continuous_id.max continuous_const) fun v => le_max_right v 0
        ).comp_aestronglyMeasurable hu).congr (Eventually.of_forall fun z => by
          simp [max_eq_left (hu0 z)])
    have hHm : AEStronglyMeasurable H ν := hcomp (continuousOn_powerPrimitive hl k)
    set f := fun z : ℝ × M => ζ z.1 ^ 2 * H z
    have hfm : AEStronglyMeasurable f ν := (hζc.pow 2).aestronglyMeasurable.mul hHm
    have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (sq_nonneg _) (hH0 z)
    have hfle : ∀ z, f z ≤ H z := fun z => mul_le_of_le_one_left (hH0 z) (hζsq z.1)
    have hfi : Integrable f ν :=
      (((integrable_const 1).add h.integrable_sq).const_mul (l ^ k)).mono' hfm
        (Eventually.of_forall fun z => by
          rw [norm_eq_abs, abs_of_nonneg (hf0 z)]
          refine ((hfle z).trans (hHle z)).trans (mul_le_mul_of_nonneg_left ?_ hlk)
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (u z.1 z.2 - 1)])
    have hf2 : Integrable (fun z => f z ^ 2) ν :=
      (h.integrable_sq.const_mul ((l ^ k) ^ 2)).mono' (hfm.pow 2)
        (Eventually.of_forall fun z => by
          rw [norm_pow, norm_eq_abs, sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (hf0 z) ((hfle z).trans (hHle z)) 2)
    have hX : ∫ z, f z ^ 2 ∂ν = ∫ z, ζ z.1 ^ 4 * powerPrimitive l k (u z.1 z.2) ^ 2 ∂ν :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [f, H]; ring)
    refine ⟨hf2.congr (Eventually.of_forall fun z => by simp only [f, H]; ring), ?_⟩
    have hQeq : ∫ z, ζ z.1 ^ 2 * (√(u z.1 z.2) * powerPrimitive l k (u z.1 z.2)) ∂ν =
        ∫ z, √(u z.1 z.2) * f z ∂ν :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [f, H]; ring)
    have hI : ∫ z, f z ∂ν ≤ Zp := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J)
        fun z hz => by simp [f, (hout z hz).1]]
      exact setIntegral_mono_on hfi.integrableOn hi' hJ fun z _ =>
        ((hfle z).trans (hHpow z)).trans (hmax z)
    have hR : (∫ z, (ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2) * powerPrimitive l k (u z.1 z.2) ∂ν) +
        ∫ z, ζ z.1 ^ 2 * (powerWeight l k (u z.1 z.2) * W z.1 z.2) ∂ν ≤
          (1 + 2 * Z ^ 2 + 2 * (K + 1)) * Zp := by
      have hd : ∀ t, deriv ζ t ^ 2 ≤ Z ^ 2 := fun t => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZ t) 2
      have h1 : ∫ z, (ζ z.1 ^ 2 + 2 * deriv ζ z.1 ^ 2) * H z ∂ν ≤ (1 + 2 * Z ^ 2) * Zp := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J)
          fun z hz => by simp [(hout z hz).1, (hout z hz).2], ← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hi'.const_mul _)
          (Eventually.of_forall fun z => ?_)
        · exact mul_nonneg (by positivity) (hH0 z)
        · exact mul_le_mul (by linarith [hd z.1, hζsq z.1]) ((hHpow z).trans (hmax z)) (hH0 z)
            (by positivity)
      have h2 : ∫ z, ζ z.1 ^ 2 * (powerWeight l k (u z.1 z.2) * W z.1 z.2) ∂ν ≤
          2 * (K + 1) * Zp := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J)
          fun z hz => by simp [(hout z hz).1]]
        have hK1 : 0 < K + 1 := by linarith
        calc ∫ z in J, ζ z.1 ^ 2 * (powerWeight l k (u z.1 z.2) * W z.1 z.2) ∂ν
            ≤ ∫ z in J, (K + 1) * max (u z.1 z.2) 1 ^ (k + 1) +
                1 / (K + 1) ^ k * W z.1 z.2 ^ (k + 1) ∂ν := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg
                (sq_nonneg _) (mul_nonneg (powerWeight_nonneg hl (hu0 z)) (hW0 z)))
                ((hi'.const_mul _).add (hWi.const_mul _)) (Eventually.of_forall fun z => ?_)
              refine (mul_le_of_le_one_left (mul_nonneg (powerWeight_nonneg hl (hu0 z)) (hW0 z))
                (hζsq z.1)).trans ((mul_le_mul_of_nonneg_right (powerWeight_le_pow hl (hu0 z))
                  (hW0 z)).trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hmax z)
                    hK1.le) le_rfl)))
              rcases le_total (W z.1 z.2) ((K + 1) * u z.1 z.2) with hw | hw
              · refine le_add_of_le_of_nonneg ?_ (by have := hW0 z; positivity)
                rw [show (K + 1) * u z.1 z.2 ^ (k + 1) =
                  u z.1 z.2 ^ k * ((K + 1) * u z.1 z.2) by ring]
                exact mul_le_mul_of_nonneg_left hw (pow_nonneg (hu0 z) k)
              · refine le_add_of_nonneg_of_le (by have := hu0 z; positivity) ?_
                rw [pow_succ (W z.1 z.2), ← mul_assoc, one_div_mul_eq_div, ← div_pow]
                refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu0 z) ?_ k) (hW0 z)
                rw [le_div_iff₀ hK1]
                linarith
          _ = (K + 1) * Zp + 1 / (K + 1) ^ k * ∫ z in J, W z.1 z.2 ^ (k + 1) ∂ν := by
              rw [integral_add (hi'.const_mul _) (hWi.const_mul _), integral_const_mul,
                integral_const_mul]
          _ ≤ (K + 1) * Zp + 1 / (K + 1) ^ k * (K ^ (k + 1) * Zp) := by gcongr
          _ ≤ 2 * (K + 1) * Zp := by
              have : K ^ (k + 1) / (K + 1) ^ k ≤ K + 1 := by
                rw [div_le_iff₀ (by positivity), ← pow_succ']
                exact pow_le_pow_left₀ hK (by linarith) _
              rw [← mul_assoc, one_div_mul_eq_div]
              nlinarith
      calc _ ≤ (1 + 2 * Z ^ 2) * Zp + 2 * (K + 1) * Zp := add_le_add h1 h2
        _ = _ := by ring
    have hstep := h.sqrt_integral_le_of_time hCS0 hCS k hl hζ hζ1 ha hb hζ0
    rw [← hX, hQeq] at hstep
    rw [← hX]
    have hsq : ∀ z : ℝ × M, √(u z.1 z.2) ^ 4 = u z.1 z.2 ^ 2 := fun z => by
      rw [show √(u z.1 z.2) ^ 4 = (√(u z.1 z.2) ^ 2) ^ 2 by ring, sq_sqrt (hu0 z)]
    simp only [mul_comm (√(u _ _)) (f _)] at hstep
    refine (sqrt_integral_sq_le_of_threshold (v := fun z => √(u z.1 z.2)) hPF (sqrt_nonneg U)
      (Eventually.of_forall hf0) hfi hf2 (continuous_sqrt.comp_aestronglyMeasurable hu)
      (h.integrable_sq.congr (Eventually.of_forall fun z => (hsq z).symm))
      ?_ hstep).trans ?_
    · rw [sq_sqrt hU]
      exact (integral_congr_ae (Eventually.of_forall hsq)).le
    · simp only [Bd]
      nlinarith [mul_le_mul_of_nonneg_left hR hLF,
        mul_le_mul_of_nonneg_left hI (show 0 ≤ 4 * PF ^ 2 * √U by positivity)]
  -- the height goes to infinity
  set g : ℕ → ℝ × M → ℝ := fun n z =>
    ζ z.1 ^ 4 * (u z.1 z.2 ^ (k + 1) / ((k + 1) * (1 + u z.1 z.2 / (n + 1 : ℝ)) ^ k)) ^ 2
  set G : ℝ × M → ℝ := fun z => ζ z.1 ^ 4 * (u z.1 z.2 ^ (k + 1) / (k + 1)) ^ 2
  have hum := hu.aemeasurable
  have hζm : AEMeasurable (fun z : ℝ × M => ζ z.1) ν := hζc.aemeasurable
  have hgm : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (g n z)) ν := fun n =>
    ((hζm.pow_const 4).mul (((hum.pow_const (k + 1)).div ((((hum.div_const _).const_add 1).pow_const
      k).const_mul _)).pow_const 2)).ennreal_ofReal
  have hgle : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal (g n z) ∂ν ≤ ENNReal.ofReal (Bd ^ 2) := by
    intro n
    have hl : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨hXi, hXle⟩ := key _ hl
    have hX2 := (sqrt_le_left hBd).1 hXle
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hX2)
    rw [ofReal_integral_eq_lintegral_ofReal hXi
      (Eventually.of_forall fun z => mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _))]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    have := hu0 z
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
      (Even.pow_nonneg (by decide) _)
    rw [div_mul_eq_div_div_swap, div_le_iff₀ (by positivity : (0 : ℝ) < k + 1), pow_succ',
      mul_div_assoc, ← div_pow, mul_comm (powerPrimitive _ k _)]
    exact mul_powerWeight_le hl (hu0 z)
  have hglim : ∀ z, Tendsto (fun n => ENNReal.ofReal (g n z)) atTop (𝓝 (ENNReal.ofReal (G z))) := by
    intro z
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (Tendsto.pow ?_ 2))
    have h1 : Tendsto (fun n : ℕ => 1 + u z.1 z.2 / (n + 1 : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_one_div (u z.1 z.2)] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u z.1 z.2)).const_add 1
    have h2 := tendsto_const_nhds (x := u z.1 z.2 ^ (k + 1)) (f := atTop (α := ℕ)) |>.div
      ((h1.pow k).const_mul (k + 1 : ℝ)) (by positivity)
    simpa [Pi.div_def, one_pow, mul_one] using h2
  have hGm : AEStronglyMeasurable G ν :=
    (hζc.pow 4).aestronglyMeasurable.mul (((hum.pow_const _).div_const _).pow_const 2
      ).aestronglyMeasurable
  have hG0 : ∀ᵐ z ∂ν, 0 ≤ G z :=
    Eventually.of_forall fun z => mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _)
  have hGle : ∫⁻ z, ENNReal.ofReal (G z) ∂ν ≤ ENNReal.ofReal (Bd ^ 2) := by
    rw [show (∫⁻ z, ENNReal.ofReal (G z) ∂ν) =
      ∫⁻ z, liminf (fun n => ENNReal.ofReal (g n z)) atTop ∂ν from
      lintegral_congr fun z => (hglim z).liminf_eq.symm]
    exact (lintegral_liminf_le' hgm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hgle))
  have hGi : Integrable G ν :=
    ⟨hGm, (hasFiniteIntegral_iff_ofReal hG0).2 (hGle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hGI : ∫ z, G z ∂ν ≤ Bd ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae hG0 hGm]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hGle
  have heq : (fun z : ℝ × M => ζ z.1 ^ 4 * u z.1 z.2 ^ (2 * (k + 1))) =
      fun z => (k + 1 : ℝ) ^ 2 * G z := funext fun z => by
    simp only [G]
    field_simp
    ring
  rw [heq, integral_const_mul, mul_pow]
  exact ⟨hGi.const_mul _, mul_le_mul_of_nonneg_left hGI (sq_nonneg _)⟩

end IsVelocityLimit

end FarTopology.InstantonClosed
