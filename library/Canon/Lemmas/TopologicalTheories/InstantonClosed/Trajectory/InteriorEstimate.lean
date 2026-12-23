/-
The interior estimate for the evolution equation of a system of Dirac type.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorEstimate.Basic

/-!
# The interior estimate on the cylinder

Let `D` be a symmetric system of Dirac type on a closed framed three-manifold and `u` a family
smooth in time and point.  Multiplied by a cut-off `ρ` in time, the time derivative of `⟪D u, u⟫`
integrates to nothing, so `∫ ρ² (|u'|² + |D u|²)` is bounded by `∫ ρ² |u' - D u|²` and
`∫ ρ'² |u|²`.  With the elliptic estimate and the commutators of first order this gains one
derivative in square mean over a shorter interval of time, in every order.

* `FarTopology.InstantonClosed.integral_cutoff_le`: the identity with a cut-off.
* `FarTopology.InstantonClosed.exists_integral_jetNorm_le`: the interior estimate in every order.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

variable {σ : Fin 3 → P →L[ℝ] P} {Y : M → P →L[ℝ] P}

/-- The defect `u' - D u` of a family in the evolution equation of the system. -/
def evolutionDefect (σ : Fin 3 → P →L[ℝ] P) (Y : M → P →L[ℝ] P) (u : ℝ → M → P) : ℝ → M → P :=
  fun t => timePartial u t - systemApply σ Y e.toFun (u t)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- The system applied to a smooth family is a smooth family. -/
theorem isSmoothFamily_systemApply (hY : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Y) {u : ℝ → M → P}
    (hu : IsSmoothFamily u) : IsSmoothFamily fun t => systemApply σ Y e.toFun (u t) := by
  refine ContMDiff.add (contMDiff_finsetSum fun i _ =>
    (σ i).contMDiff.comp (contMDiff_deriv_family e hu i)) ?_
  exact Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (P →L[ℝ] P))
    (hY.comp contMDiff_snd) hu

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- The derivative in time passes the system. -/
theorem hasDerivAt_systemApply {u : ℝ → M → P} (hu : IsSmoothFamily u) (t : ℝ) (x : M) :
    HasDerivAt (fun s => systemApply σ Y e.toFun (u s) x)
      (systemApply σ Y e.toFun (timePartial u t) x) t :=
  (HasDerivAt.fun_sum fun i _ =>
    (σ i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_deriv_family e hu i t x)).add
      ((Y x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timePartial hu t x))

variable (hY : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Y)
  (hsymm : ∀ f g : M → P, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ g →
    ∫ x, ⟪systemApply σ Y e.toFun f x, g x⟫ ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪f x, systemApply σ Y e.toFun g x⟫ ∂Manifold.frameVolume e.toFun)

include hY hsymm

omit [FiniteDimensional ℝ P] in
/-- **The identity with a cut-off.**  If `|ρ| ≤ B` and `|ρ'| ≤ c` and `ρ` vanishes at the ends, the
square means of the derivative in time and of the system applied to the family, weighted by `ρ²`,
are bounded by those of the defect and the family. -/
theorem integral_cutoff_le {u : ℝ → M → P} (hu : IsSmoothFamily u) {ρ ρ' : ℝ → ℝ} {a b B c : ℝ}
    (hab : a ≤ b) (hρ : ∀ t, HasDerivAt ρ (ρ' t) t) (hρ' : Continuous ρ') (ha : ρ a = 0)
    (hb : ρ b = 0) (hB : ∀ t ∈ Icc a b, |ρ t| ≤ B) (hc : ∀ t ∈ Icc a b, |ρ' t| ≤ c) :
    ∫ t in a..b, ρ t ^ 2 * (meanNorm e.toFun (timePartial u t) ^ 2 +
        meanNorm e.toFun (systemApply σ Y e.toFun (u t)) ^ 2) ≤
      2 * B ^ 2 * (∫ t in a..b, meanNorm e.toFun (evolutionDefect e σ Y u t) ^ 2) +
        4 * c ^ 2 * ∫ t in a..b, meanNorm e.toFun (u t) ^ 2 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  set D := fun t => systemApply σ Y e.toFun (u t)
  have hd : IsSmoothFamily (timePartial u) := contMDiff_timeDeriv hu
  have hD : IsSmoothFamily D := isSmoothFamily_systemApply e hY hu
  have hdD : IsSmoothFamily fun t => systemApply σ Y e.toFun (timePartial u t) :=
    isSmoothFamily_systemApply e hY hd
  have hf : IsSmoothFamily (evolutionDefect e σ Y u) := hd.sub hD
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsl : ∀ {g : ℝ → M → P}, IsSmoothFamily g → ∀ t, Continuous (g t) := fun hg t =>
    (contMDiff_slice hg t).continuous
  set F := fun t => ∫ x, ⟪D t x, u t x⟫ ∂μ
  set I := fun t => ∫ x, ⟪timePartial u t x, D t x⟫ ∂μ
  have hF : ∀ t, HasDerivAt F (2 * I t) t := fun t => by
    refine (hasDerivAt_integral_family e (f := fun s x => ⟪D s x, u s x⟫)
      (f' := fun s x => ⟪D s x, timePartial u s x⟫ +
        ⟪systemApply σ Y e.toFun (timePartial u s) x, u s x⟫)
      (fun s => (hsl hD s).inner (hsl hu s))
      ((hD.continuous.inner hd.continuous).add (hdD.continuous.inner hu.continuous))
      (fun s x => (hasDerivAt_systemApply e hu s x).inner ℝ (hasDerivAt_timePartial hu s x))
      t).congr_deriv ?_
    rw [integral_add (hint ((hsl hD t).inner (hsl hd t))) (hint ((hsl hdD t).inner (hsl hu t))),
      hsymm _ _ (contMDiff_slice hd t) (contMDiff_slice hu t), two_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  have hIc : Continuous I := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun t x => ⟪timePartial u t x, D t x⟫) (hd.continuous.inner hD.continuous)
      isCompact_univ
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun t => (hρ t).continuousAt
  have hzero : ∫ t in a..b, (2 * ρ t * ρ' t * F t + ρ t ^ 2 * (2 * I t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ρ t ^ 2 * F t)
      (fun t _ => (((hρ t).fun_pow 2).fun_mul (hF t)).congr_deriv (by push_cast; ring))
      ((by fun_prop : Continuous fun t => 2 * ρ t * ρ' t * F t + ρ t ^ 2 * (2 * I t))
        |>.intervalIntegrable a b), ha, hb]
    ring
  set m := fun (g : ℝ → M → P) t => meanNorm e.toFun (g t) ^ 2
  have hm : ∀ {g : ℝ → M → P}, IsSmoothFamily g → Continuous (m g) := fun hg =>
    (continuous_meanNorm e hg.continuous).pow 2
  have hsq : ∀ t, m (timePartial u) t + m D t = m (evolutionDefect e σ Y u) t + 2 * I t :=
    fun t => by
    simp only [m, I, evolutionDefect]
    rw [meanNorm_sq e.isFrame (hsl hd t), meanNorm_sq e.isFrame (hsl hD t),
      meanNorm_sq e.isFrame ((hsl hd t).sub (hsl hD t)),
      ← integral_add (hint ((hsl hd t).norm.fun_pow 2))
        (hint ((hsl hD t).norm.fun_pow 2)), ← integral_const_mul,
      ← integral_add (hint (((hsl hd t).sub (hsl hD t)).norm.fun_pow 2))
        (hint (((hsl hd t).inner (hsl hD t)).const_mul 2))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, norm_sub_sq_real]
    ring
  have hFle : ∀ t, |F t| ≤ meanNorm e.toFun (D t) * meanNorm e.toFun (u t) := fun t => by
    have h := abs_real_inner_le_norm (FrameFields.mk e.isFrame _ (contMDiff_slice hD t))
      (FrameFields.mk e.isFrame _ (contMDiff_slice hu t))
    rwa [FrameFields.inner_def, FrameFields.norm_eq, FrameFields.norm_eq] at h
  have hpt : ∀ t ∈ Icc a b, ρ t ^ 2 * (m (timePartial u) t + m D t) ≤
      2 * B ^ 2 * m (evolutionDefect e σ Y u) t + 4 * c ^ 2 * m u t +
        2 * (2 * ρ t * ρ' t * F t + ρ t ^ 2 * (2 * I t)) := fun t ht => by
    have h1 : ρ t ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (hB t ht)).1 (abs_le.1 (hB t ht)).2
    have h2 : ρ' t ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 (hc t ht)).1 (abs_le.1 (hc t ht)).2
    have h3 : -(4 * ρ t * ρ' t * F t) ≤ ρ t ^ 2 * m D t + 4 * ρ' t ^ 2 * m u t := by
      have hn : |4 * ρ t * ρ' t * F t| ≤
          4 * |ρ t| * |ρ' t| * (meanNorm e.toFun (D t) * meanNorm e.toFun (u t)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left (hFle t) (by positivity)
      have := neg_abs_le (4 * ρ t * ρ' t * F t)
      simp only [m]
      nlinarith [sq_nonneg (|ρ t| * meanNorm e.toFun (D t) - 2 * |ρ' t| * meanNorm e.toFun (u t)),
        sq_abs (ρ t), sq_abs (ρ' t)]
    have hm0 : ∀ g : ℝ → M → P, 0 ≤ m g t := fun g => sq_nonneg _
    nlinarith [hsq t, mul_le_mul_of_nonneg_right h1 (hm0 (evolutionDefect e σ Y u)),
      mul_le_mul_of_nonneg_right h2 (hm0 u), mul_nonneg (sq_nonneg (ρ t)) (hm0 (timePartial u))]
  have hR : IntervalIntegrable (fun t => 2 * (2 * ρ t * ρ' t * F t + ρ t ^ 2 * (2 * I t)))
      volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
  have hA := ((hm hf).const_mul (2 * B ^ 2)).intervalIntegrable (μ := volume) a b
  have hU := ((hm hu).const_mul (4 * c ^ 2)).intervalIntegrable (μ := volume) a b
  calc ∫ t in a..b, ρ t ^ 2 * (m (timePartial u) t + m D t)
      ≤ ∫ t in a..b, (2 * B ^ 2 * m (evolutionDefect e σ Y u) t + 4 * c ^ 2 * m u t +
          2 * (2 * ρ t * ρ' t * F t + ρ t ^ 2 * (2 * I t))) :=
        intervalIntegral.integral_mono_on hab
          (((hρc.pow 2).mul ((hm hd).add (hm hD))).intervalIntegrable a b) ((hA.add hU).add hR) hpt
    _ = 2 * B ^ 2 * (∫ t in a..b, m (evolutionDefect e σ Y u) t) +
          4 * c ^ 2 * ∫ t in a..b, m u t := by
        rw [intervalIntegral.integral_add (hA.add hU) hR, intervalIntegral.integral_add hA hU,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hzero]
        ring

variable (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)

include hskew hcl

/-- **The interior estimate in square mean.**  On the interval shorter by `δ` at both ends one
derivative more of the family and its derivative in time are bounded by the defect and the family
on the whole interval. -/
theorem exists_integral_jetNorm_one_le {δ L : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → M → P, IsSmoothFamily u → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun 1 (u t) ^ 2 +
          jetNorm e.toFun 0 (timePartial u t) ^ 2) ≤
        C * ∫ t in a..b, (jetNorm e.toFun 0 (evolutionDefect e σ Y u t) ^ 2 +
          jetNorm e.toFun 0 (u t) ^ 2) := by
  obtain ⟨G, hG0, hG⟩ := jetNorm_succ_le_of_diracType e.isFrame hskew hcl hY 0
  set N := 2 * G ^ 2 + 1
  refine ⟨N / δ ^ 4 * (2 * (L ^ 2) ^ 2 + 4 * L ^ 2) + 2 * G ^ 2, by positivity,
    fun u hu a b hab hbL => ?_⟩
  set f := evolutionDefect e σ Y u
  set D := fun t => systemApply σ Y e.toFun (u t)
  have hd : IsSmoothFamily (timePartial u) := contMDiff_timeDeriv hu
  have hD : IsSmoothFamily D := isSmoothFamily_systemApply e hY hu
  have hf : IsSmoothFamily f := hd.sub hD
  have hj : ∀ {g : ℝ → M → P}, IsSmoothFamily g → ∀ k, Continuous fun t =>
      jetNorm e.toFun k (g t) ^ 2 := fun hg k => (continuous_jetNorm e hg k).pow 2
  set ρ : ℝ → ℝ := fun t => (t - a) * (b - t)
  have hρ : ∀ t, HasDerivAt ρ (a + b - 2 * t) t := fun t =>
    (((hasDerivAt_id' t).sub_const a).fun_mul ((hasDerivAt_id' t).const_sub b)).congr_deriv
      (by ring)
  have hL : 0 ≤ L := by linarith
  have hcut := integral_cutoff_le e hY hsymm hu (ρ := ρ) (ρ' := fun t => a + b - 2 * t)
    (a := a) (b := b) (B := L ^ 2) (c := L) (by linarith) hρ (by fun_prop) (by simp [ρ])
    (by simp [ρ])
    (fun t ht => by
      rw [abs_of_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])), sq]
      exact mul_le_mul (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.2]) hL)
    fun t ht => abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set q := fun t => meanNorm e.toFun (timePartial u t) ^ 2 + meanNorm e.toFun (D t) ^ 2
  have hq : Continuous q := (hj hd 0).add (hj hD 0)
  have hq0 : ∀ t, 0 ≤ q t := fun t => by positivity
  set R := fun t => jetNorm e.toFun 0 (f t) ^ 2 + jetNorm e.toFun 0 (u t) ^ 2
  have hR : Continuous R := (hj hf 0).add (hj hu 0)
  have hR0 : ∀ t, 0 ≤ R t := fun t => by positivity
  have hρc : Continuous ρ := by fun_prop
  have hsub : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      ∫ t in (a + δ)..(b - δ), g t ≤ ∫ t in a..b, g t := fun g hg hg0 =>
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hg0) (hg.intervalIntegrable _ _)
  have hin : ∫ t in (a + δ)..(b - δ), q t ≤
      (2 * (L ^ 2) ^ 2 + 4 * L ^ 2) / δ ^ 4 * ∫ t in a..b, R t := by
    have h1 : ∫ t in (a + δ)..(b - δ), δ ^ 4 * q t ≤
        ∫ t in (a + δ)..(b - δ), ρ t ^ 2 * q t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hq.const_mul _).intervalIntegrable _ _)
        (((hρc.pow 2).mul hq).intervalIntegrable _ _) fun t ht => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hq0 t)
      rw [show δ ^ 4 = (δ * δ) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by linarith [ht.1]) (by linarith [ht.2]) hδ.le (by linarith [ht.1])) 2
    have h2 := h1.trans (hsub _ ((hρc.pow 2).mul hq) fun t => mul_nonneg (sq_nonneg _) (hq0 t))
    rw [intervalIntegral.integral_const_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    refine h2.trans (hcut.trans ?_)
    have hA : ∫ t in a..b, meanNorm e.toFun (f t) ^ 2 ≤ ∫ t in a..b, R t :=
      intervalIntegral.integral_mono_on (by linarith) ((hj hf 0).intervalIntegrable _ _)
        (hR.intervalIntegrable _ _) fun t _ => le_add_of_nonneg_right (sq_nonneg _)
    have hB : ∫ t in a..b, meanNorm e.toFun (u t) ^ 2 ≤ ∫ t in a..b, R t :=
      intervalIntegral.integral_mono_on (by linarith) ((hj hu 0).intervalIntegrable _ _)
        (hR.intervalIntegrable _ _) fun t _ => le_add_of_nonneg_left (sq_nonneg _)
    calc 2 * (L ^ 2) ^ 2 * (∫ t in a..b, meanNorm e.toFun (f t) ^ 2) +
          4 * L ^ 2 * ∫ t in a..b, meanNorm e.toFun (u t) ^ 2
        ≤ 2 * (L ^ 2) ^ 2 * (∫ t in a..b, R t) + 4 * L ^ 2 * ∫ t in a..b, R t :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
            (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = _ := by ring
  have hpt : ∀ t, jetNorm e.toFun 1 (u t) ^ 2 + jetNorm e.toFun 0 (timePartial u t) ^ 2 ≤
      N * q t + 2 * G ^ 2 * R t := fun t => by
    have h := hG (u t) (contMDiff_slice hu t)
    have hsq := pow_le_pow_left₀ (jetNorm_nonneg _ _) h 2
    simp only [N, q, R, D, jetNorm] at hsq ⊢
    nlinarith [sq_nonneg (G * (meanNorm e.toFun (systemApply σ Y e.toFun (u t)) -
      meanNorm e.toFun (u t))), sq_nonneg (G * meanNorm e.toFun (f t)),
      sq_nonneg (meanNorm e.toFun (systemApply σ Y e.toFun (u t))),
      sq_nonneg (G * meanNorm e.toFun (timePartial u t))]
  calc ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun 1 (u t) ^ 2 +
        jetNorm e.toFun 0 (timePartial u t) ^ 2)
      ≤ ∫ t in (a + δ)..(b - δ), (N * q t + 2 * G ^ 2 * R t) :=
        intervalIntegral.integral_mono_on (by linarith)
          (((hj hu 1).add (hj hd 0)).intervalIntegrable _ _)
          (((hq.const_mul N).add (hR.const_mul (2 * G ^ 2))).intervalIntegrable _ _)
          fun t _ => hpt t
    _ = N * (∫ t in (a + δ)..(b - δ), q t) + 2 * G ^ 2 * ∫ t in (a + δ)..(b - δ), R t := by
        rw [intervalIntegral.integral_add ((hq.const_mul N).intervalIntegrable _ _)
          ((hR.const_mul (2 * G ^ 2)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ N * ((2 * (L ^ 2) ^ 2 + 4 * L ^ 2) / δ ^ 4 * ∫ t in a..b, R t) +
          2 * G ^ 2 * ∫ t in a..b, R t :=
        add_le_add (mul_le_mul_of_nonneg_left hin (by positivity))
          (mul_le_mul_of_nonneg_left (hsub R hR hR0) (by positivity))
    _ = _ := by ring

/-- **The interior estimate in every order.** -/
theorem exists_integral_jetNorm_le (k : ℕ) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → M → P, IsSmoothFamily u → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun (k + 1) (u t) ^ 2 +
          jetNorm e.toFun k (timePartial u t) ^ 2) ≤
        C * ∫ t in a..b, (jetNorm e.toFun k (evolutionDefect e σ Y u t) ^ 2 +
          jetNorm e.toFun k (u t) ^ 2) := by
  induction k with
  | zero => exact exists_integral_jetNorm_one_le e hY hsymm hskew hcl hδ
  | succ k ih =>
    obtain ⟨C₀, hC₀, h0⟩ := exists_integral_jetNorm_one_le e hY hsymm hskew hcl (L := L) hδ
    obtain ⟨C, hC, hC'⟩ := ih
    choose Z Y' hZ hY' hcomm using fun j => exists_firstOrder_commutator e.isFrame (σ := σ) hY j
    choose B hB hB' using fun j => exists_jetNorm_firstOrder_le e.isFrame k (hZ j) (hY' j)
    set Bs := ∑ j, B j
    have hBs : ∀ j, B j ≤ Bs := fun j =>
      Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j)
    refine ⟨4 * (C₀ + 3 * C * (2 + 2 * Bs ^ 2 + 1)), by positivity, fun u hu a b hab hbL => ?_⟩
    set f := evolutionDefect e σ Y u
    have hf : IsSmoothFamily f := (contMDiff_timeDeriv hu).sub (isSmoothFamily_systemApply e hY hu)
    have hd : IsSmoothFamily (timePartial u) := contMDiff_timeDeriv hu
    set R := fun t => jetNorm e.toFun (k + 1) (f t) ^ 2 + jetNorm e.toFun (k + 1) (u t) ^ 2
    have hj : ∀ {g : ℝ → M → P}, IsSmoothFamily g → ∀ m, Continuous fun t =>
        jetNorm e.toFun m (g t) ^ 2 := fun hg m => (continuous_jetNorm e hg m).pow 2
    have hR : Continuous R := (hj hf _).add (hj hu _)
    -- the derivatives of the family along the frame
    set w := fun (j : Fin 3) t => Manifold.frameDeriv e.toFun j (u t)
    have hw : ∀ j, IsSmoothFamily (w j) := fun j => contMDiff_deriv_family e hu j
    have hwd : ∀ j t, timePartial (w j) t = Manifold.frameDeriv e.toFun j (timePartial u t) :=
      fun j t => funext fun x => (hasDerivAt_deriv_family e hu j t x).deriv
    have hpt : ∀ j t, jetNorm e.toFun k (evolutionDefect e σ Y (w j) t) ^ 2 +
        jetNorm e.toFun k (w j t) ^ 2 ≤ (2 + 2 * Bs ^ 2 + 1) * R t := fun j t => by
      have hD : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ (systemApply σ Y e.toFun (u t)) :=
        contMDiff_systemApply e.isFrame hY (contMDiff_slice hu t)
      have hFO := contMDiff_firstOrder e.isFrame (hZ j) (hY' j) (contMDiff_slice hu t)
      have heq : evolutionDefect e σ Y (w j) t = Manifold.frameDeriv e.toFun j (f t) -
          fun x => (∑ i, Z j i x (Manifold.frameDeriv e.toFun i (u t) x)) + Y' j x (u t x) := by
        show timePartial (w j) t - systemApply σ Y e.toFun (Manifold.frameDeriv e.toFun j (u t)) = _
        have hsplit : Manifold.frameDeriv e.toFun j (timePartial u t) =
            Manifold.frameDeriv e.toFun j (f t) +
              Manifold.frameDeriv e.toFun j (systemApply σ Y e.toFun (u t)) := by
          rw [← frameDeriv_add' j (contMDiff_slice hf t) hD,
            show f t + systemApply σ Y e.toFun (u t) = timePartial u t from sub_add_cancel _ _]
        rw [hwd, hcomm j (u t) (contMDiff_slice hu t), hsplit]
        abel
      have h1 : jetNorm e.toFun k (evolutionDefect e σ Y (w j) t) ≤
          jetNorm e.toFun (k + 1) (f t) + Bs * jetNorm e.toFun (k + 1) (u t) := by
        rw [heq]
        refine (jetNorm_sub_le e.isFrame k
          (contMDiff_frameDeriv' e.isFrame j (contMDiff_slice hf t)) hFO).trans ?_
        exact add_le_add (jetNorm_frameDeriv_le _ _ _) ((hB' j _ (contMDiff_slice hu t)).trans
          (mul_le_mul_of_nonneg_right (hBs j) (jetNorm_nonneg _ _)))
      have h2 := jetNorm_frameDeriv_le (e := e.toFun) k (u t) j
      have h1' := pow_le_pow_left₀ (jetNorm_nonneg _ _) h1 2
      have h2' := pow_le_pow_left₀ (jetNorm_nonneg _ _) h2 2
      simp only [R, w] at h1' h2' ⊢
      nlinarith [sq_nonneg (jetNorm e.toFun (k + 1) (f t) - Bs * jetNorm e.toFun (k + 1) (u t)),
        sq_nonneg (Bs * jetNorm e.toFun (k + 1) (f t)), sq_nonneg (jetNorm e.toFun (k + 1) (u t)),
        sq_nonneg (jetNorm e.toFun (k + 1) (f t))]
    have hwint : ∀ j, ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun (k + 1) (w j t) ^ 2 +
        jetNorm e.toFun k (timePartial (w j) t) ^ 2) ≤
          C * (2 + 2 * Bs ^ 2 + 1) * ∫ t in a..b, R t := fun j => by
      refine (hC' (w j) (hw j) a b hab hbL).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith)
        (((hj ((contMDiff_timeDeriv (hw j)).sub (isSmoothFamily_systemApply e hY (hw j))) k).add
          (hj (hw j) k)).intervalIntegrable _ _)
        ((hR.const_mul _).intervalIntegrable _ _) fun t _ => hpt j t
    have h0int : ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun 1 (u t) ^ 2 +
        jetNorm e.toFun 0 (timePartial u t) ^ 2) ≤ C₀ * ∫ t in a..b, R t := by
      refine (h0 u hu a b hab hbL).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      refine intervalIntegral.integral_mono_on (by linarith)
        (((hj hf 0).add (hj hu 0)).intervalIntegrable _ _) (hR.intervalIntegrable _ _) fun t _ => ?_
      exact add_le_add (pow_le_pow_left₀ (jetNorm_nonneg _ _) (jetNorm_mono (Nat.zero_le _) _) 2)
        (pow_le_pow_left₀ (jetNorm_nonneg _ _) (jetNorm_mono (Nat.zero_le _) _) 2)
    set Q := fun t => (jetNorm e.toFun 1 (u t) ^ 2 + jetNorm e.toFun 0 (timePartial u t) ^ 2) +
      ∑ j, (jetNorm e.toFun (k + 1) (w j t) ^ 2 + jetNorm e.toFun k (timePartial (w j) t) ^ 2)
    have hQ : Continuous Q := ((hj hu 1).add (hj hd 0)).add
      (continuous_finsetSum _ fun j _ => (hj (hw j) _).add (hj (contMDiff_timeDeriv (hw j)) k))
    have hle : ∀ t, jetNorm e.toFun (k + 2) (u t) ^ 2 +
        jetNorm e.toFun (k + 1) (timePartial u t) ^ 2 ≤ 4 * Q t := fun t => by
      have hu0 : 0 ≤ meanNorm e.toFun (u t) := jetNorm_nonneg (e := e.toFun) 0 (u t)
      have hu1' := pow_le_pow_left₀ hu0 (meanNorm_le_jetNorm (e := e.toFun) 1 (u t)) 2
      rw [show jetNorm e.toFun (k + 2) (u t) = meanNorm e.toFun (u t) +
          ∑ j, jetNorm e.toFun (k + 1) (w j t) from rfl,
        show jetNorm e.toFun (k + 1) (timePartial u t) = meanNorm e.toFun (timePartial u t) +
          ∑ j, jetNorm e.toFun k (Manifold.frameDeriv e.toFun j (timePartial u t)) from rfl]
      simp only [Q, hwd, Fin.sum_univ_three]
      rw [show jetNorm e.toFun 0 (timePartial u t) = meanNorm e.toFun (timePartial u t) from rfl]
      linarith [four_sq_le (meanNorm e.toFun (u t)) (jetNorm e.toFun (k + 1) (w 0 t))
          (jetNorm e.toFun (k + 1) (w 1 t)) (jetNorm e.toFun (k + 1) (w 2 t)),
        four_sq_le (meanNorm e.toFun (timePartial u t))
          (jetNorm e.toFun k (Manifold.frameDeriv e.toFun 0 (timePartial u t)))
          (jetNorm e.toFun k (Manifold.frameDeriv e.toFun 1 (timePartial u t)))
          (jetNorm e.toFun k (Manifold.frameDeriv e.toFun 2 (timePartial u t)))]
    have hsum : ∫ t in (a + δ)..(b - δ), Q t =
        (∫ t in (a + δ)..(b - δ),
          (jetNorm e.toFun 1 (u t) ^ 2 + jetNorm e.toFun 0 (timePartial u t) ^ 2)) +
        ∑ j, ∫ t in (a + δ)..(b - δ),
          (jetNorm e.toFun (k + 1) (w j t) ^ 2 + jetNorm e.toFun k (timePartial (w j) t) ^ 2) := by
      have hc1 : Continuous fun t =>
          jetNorm e.toFun 1 (u t) ^ 2 + jetNorm e.toFun 0 (timePartial u t) ^ 2 :=
        (hj hu 1).add (hj hd 0)
      have hc2 : ∀ j : Fin 3, Continuous fun t =>
          jetNorm e.toFun (k + 1) (w j t) ^ 2 + jetNorm e.toFun k (timePartial (w j) t) ^ 2 :=
        fun j => (hj (hw j) _).add (hj (contMDiff_timeDeriv (hw j)) k)
      simp only [Q]
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        ((continuous_finsetSum _ fun j _ => hc2 j).intervalIntegrable _ _),
        intervalIntegral.integral_finsetSum fun j _ => (hc2 j).intervalIntegrable _ _]
    calc ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun (k + 2) (u t) ^ 2 +
          jetNorm e.toFun (k + 1) (timePartial u t) ^ 2)
        ≤ ∫ t in (a + δ)..(b - δ), 4 * Q t :=
          intervalIntegral.integral_mono_on (by linarith)
            (((hj hu _).add (hj hd _)).intervalIntegrable _ _)
            ((hQ.const_mul 4).intervalIntegrable _ _) fun t _ => hle t
      _ ≤ 4 * (C₀ * (∫ t in a..b, R t) + ∑ _j : Fin 3, C * (2 + 2 * Bs ^ 2 + 1) *
            ∫ t in a..b, R t) := by
          rw [intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [hsum]
          exact add_le_add h0int (Finset.sum_le_sum fun j _ => hwint j)
      _ = _ := by simp; ring

end FarTopology.InstantonClosed
