/-
The gauge fixing row of the linearised operator of a trajectory, by pure gauge sections.
-/
import Canon.Lemmas.Analysis.ExponentialIntegrable
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Decaying paths which vanish

* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_cutoff`: a non-negative density is zero if
  against every cut-off it is the integral of the derivative of the cut-off against an integrable
  function.
* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_row`: a decaying path of pairs without functions
  vanishes if it is orthogonal to a path of pairs with the same forms.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℝ → Form M} {F : ℝ → M → ℍ[ℝ]}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M}

/-- A non-negative density is zero if against every cut-off it is the integral of the derivative
of the cut-off against an integrable function. -/
theorem eq_zero_of_cutoff {g h : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hhi : Integrable h) (key : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, χ t * g t = -∫ t, deriv χ t * h t) : ∀ t, g t = 0 := by
  intro t₀
  set b₀ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  set b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := (b.contDiff (n := ⊤)).continuous_deriv (by simp)
    |>.bounded_above_of_compact_support b.hasCompactSupport.deriv
  have hb₀ : Integrable fun t => b₀ t * g t :=
    (b₀.continuous.mul hgc).integrable_of_hasCompactSupport b₀.hasCompactSupport.mul_right
  have hle : ∀ n : ℕ, |t₀| + 2 ≤ n → ∫ t, b₀ t * g t ≤ D / n * ∫ t, ‖h t‖ := fun n hn => by
    have hn0 : (0 : ℝ) < n := (add_pos_of_nonneg_of_pos (abs_nonneg t₀) zero_lt_two).trans_le hn
    set χ : ℝ → ℝ := fun t => b (t / n)
    have hχ : ContDiff ℝ ∞ χ := b.contDiff.comp (contDiff_id.div_const _)
    have hχc : HasCompactSupport χ := HasCompactSupport.intro
      (isCompact_Icc (a := -(2 * (n : ℝ))) (b := 2 * n)) fun t ht => b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, le_div_iff₀ hn0]
        exact (not_le.1 fun hle => ht (abs_le.1 hle)).le)
    calc ∫ t, b₀ t * g t ≤ ∫ t, χ t * g t := by
          refine integral_mono hb₀
            ((hχ.continuous.mul hgc).integrable_of_hasCompactSupport hχc.mul_right) fun t => ?_
          rcases le_or_gt |t| n with ht | ht
          · refine mul_le_mul_of_nonneg_right (le_of_le_of_eq b₀.le_one (Eq.symm ?_)) (hg0 t)
            exact b.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0]
              exact (div_le_one hn0).2 ht)
          · rw [b₀.zero_of_le_dist (show b₀.rOut ≤ dist t t₀ by
              show (2 : ℝ) ≤ dist t t₀
              rw [Real.dist_eq]
              exact (le_sub_iff_add_le'.2 (hn.trans ht.le)).trans (abs_sub_abs_le_abs_sub t t₀)),
                  zero_mul]
            exact mul_nonneg b.nonneg (hg0 t)
      _ = -∫ t, deriv χ t * h t := key χ hχ hχc
      _ ≤ ‖∫ t, deriv χ t * h t‖ := neg_le_abs _
      _ ≤ ∫ t, D / n * ‖h t‖ := norm_integral_le_of_norm_le (hhi.norm.const_mul _)
            (.of_forall fun t => by
              have hd : deriv χ t = deriv b (t / n) / n :=
                ((((b.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
                  ((hasDerivAt_id t).div_const (n : ℝ))).congr_deriv
                    (by simp [div_eq_mul_inv, mul_comm])).deriv
              rw [norm_mul, hd, norm_div, Real.norm_natCast]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hD _) hn0.le) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  have hlim : Tendsto (fun n : ℕ => D / n * ∫ t, ‖h t‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat D).mul_const (∫ t, ‖h t‖)
  have hz : ∫ t, b₀ t * g t = 0 := le_antisymm
    (ge_of_tendsto hlim (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (|t₀| + 2))).mono hle))
    (integral_nonneg fun t => mul_nonneg b₀.nonneg (hg0 t))
  have := congrFun (((b₀.continuous.mul hgc).ae_eq_iff_eq volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun t => mul_nonneg b₀.nonneg (hg0 t)) hb₀).1 hz)) t₀
  have h1 : b₀ t₀ * g t₀ = 0 := this
  rwa [b₀.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul] at h1

/-- A decaying path of pairs without functions vanishes if it is orthogonal to a path of pairs
with the same forms. -/
theorem eq_zero_of_row {c : PairPath M} (hη0 : ∀ t x, (c t).1 x = 0)
    (hb : ∀ a, IsSmoothFamily fun t => (c t).2 a) (hsmall : IsExpSmall e univ c) {v : PairPath M}
    (huw : ∀ t, (v t).2 = (c t).2)
    (h0 : ∫ t, ∫ x, pairInner (v t) (c t) x ∂Manifold.frameVolume e.toFun = 0) : c = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun with hμ
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpar : ∀ {f : ℝ → M → ℝ}, (Continuous fun p : ℝ × M => f p.1 p.2) →
      Continuous fun t => ∫ x, f t x ∂μ := fun {f} hf => by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := f) hf
      (isCompact_univ (X := M))
  have hzero : ∀ {f : M → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ = 0 → ∀ x, f x = 0 :=
    fun hf h0 h x => congrFun ((hf.ae_eq_iff_eq μ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg h0 (hint hf)).1 h)) x
  obtain ⟨δ, hδ, hbd⟩ := hsmall
  obtain ⟨C₀, hC₀⟩ := hbd 0 []
  set q : ℝ → M → ℝ := fun t x => ∑ a, ⟪(c t).2 a x, (c t).2 a x⟫
  have hqc : Continuous fun p : ℝ × M => q p.1 p.2 :=
    continuous_finsetSum _ fun a _ => (hb a).continuous.inner (hb a).continuous
  have hq : ∀ t, ∫ x, pairInner (v t) (c t) x ∂μ = ∫ x, q t x ∂μ :=
    fun t => by simp [pairInner, huw, q, hη0 t]
  simp only [hq] at h0
  have hqi : Integrable fun t => ∫ x, q t x ∂μ := by
    refine ((integrable_exp_neg_abs_time (add_pos hδ hδ)).const_mul
      (3 * (|C₀| * |C₀|) * μ.real univ)).mono' (hpar hqc).aestronglyMeasurable
        (.of_forall fun t => ?_)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint (continuous_norm.comp
      (hqc.comp (continuous_const.prodMk continuous_id))))
      (integrable_const (3 * (|C₀| * |C₀|) * Real.exp (-(δ + δ) * |t|))) fun x => ?_).trans_eq ?_)
    · refine (norm_sum_le_of_le _ (n := fun _ : Fin 3 =>
        |C₀| * |C₀| * Real.exp (-(δ + δ) * |t|)) fun a _ => ?_).trans_eq (by simp; ring)
      rw [show -(δ + δ) * |t| = -δ * |t| + -δ * |t| by ring, Real.exp_add, mul_mul_mul_comm]
      have hle := ((hC₀ t trivial x).2 a).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hle hle (norm_nonneg _) (by positivity))
    · rw [integral_const, smul_eq_mul]
      ring
  have hq0 : ∀ t, ∫ x, q t x ∂μ = 0 := fun t => congrFun (((hpar hqc).ae_eq_iff_eq volume
    continuous_const).1 ((integral_eq_zero_iff_of_nonneg (fun t => integral_nonneg fun x =>
      Finset.sum_nonneg fun a _ => real_inner_self_nonneg) hqi).1 h0)) t
  funext t
  refine Prod.ext (funext fun x => hη0 t x) (funext fun a => funext fun x => ?_)
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => real_inner_self_nonneg).1 (hzero (hqc.comp (continuous_const.prodMk continuous_id))
      (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg) (hq0 t) x) a
        (Finset.mem_univ a))

end FarTopology.InstantonClosed.Cylinder

end
