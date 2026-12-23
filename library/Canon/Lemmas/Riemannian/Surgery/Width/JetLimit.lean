/-
Limits of integrals of quantities of second order along converging maps.
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of integrals of quantities of second order

When maps tend uniformly, their derivatives in `L⁴` and their second derivatives in `L²`, the
integral of a quantity that is continuous in these three and grows at most like `|P|⁴ + |H|²` tends
to the integral for the limit.  So an inequality between such integrals for smooth maps holds for
the limit.

* `Riemannian.Width.tendsto_integral_of_varying_bound`: dominated convergence with bounds that
  vary and have converging integrals.
* `Riemannian.Width.tendsto_integral_of_growth`: the statement above.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace Riemannian.Width

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Dominated convergence with varying bounds whose integrals converge. -/
theorem tendsto_integral_of_varying_bound {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hG : ∀ n, Integrable (G n) μ) (hg : Integrable g μ)
    (hFG : ∀ n, ∀ᵐ a ∂μ, |F n a| ≤ G n a)
    (hFf : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a)))
    (hGg : ∀ᵐ a ∂μ, Tendsto (fun n => G n a) atTop (𝓝 (g a)))
    (hint : Tendsto (fun n => ∫ a, G n a ∂μ) atTop (𝓝 (∫ a, g a ∂μ))) :
    Integrable f μ ∧ Tendsto (fun n => ∫ a, F n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop hF hFf
  have hfg : ∀ᵐ a ∂μ, |f a| ≤ g a := by
    filter_upwards [hFf, hGg, ae_all_iff.2 hFG] with a h1 h2 h3
    exact le_of_tendsto_of_tendsto' h1.abs h2 h3
  have hf : Integrable f μ := hg.mono' hfm (by simpa [Real.norm_eq_abs] using hfg)
  refine ⟨hf, ?_⟩
  -- the bounds converge in `L¹`
  have hneg : Tendsto (fun n => ∫ a, max (g a - G n a) 0 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun n a => max (g a - G n a) 0)
      (f := fun _ => (0 : ℝ)) (fun a => |g a|)
      (fun n => ((hg.sub (hG n)).aestronglyMeasurable.sup aestronglyMeasurable_const))
      hg.abs (fun n => ?_) ?_
    · simpa using h
    · filter_upwards [hFG n] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (g a), (abs_nonneg _).trans ha]) (abs_nonneg _)
    · filter_upwards [hGg] with a ha
      simpa using ((tendsto_const_nhds (x := g a)).sub ha).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hpos : Tendsto (fun n => ∫ a, max (G n a - g a) 0 ∂μ) atTop (𝓝 0) := by
    have e : ∀ n, ∫ a, max (G n a - g a) 0 ∂μ =
        ((∫ a, G n a ∂μ) - ∫ a, g a ∂μ) + ∫ a, max (g a - G n a) 0 ∂μ := fun n => by
      have h1 : Integrable (fun a => max (g a - G n a) 0) μ :=
        (hg.sub (hG n)).pos_part
      rw [← integral_sub (hG n) hg, ← integral_add (f := fun a => G n a - g a) ((hG n).sub hg) h1]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      simp only
      rcases le_total (g a) (G n a) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp only [e]
    simpa using (hint.sub_const (∫ a, g a ∂μ)).add hneg
  -- truncate at the limiting bound
  set T : ℕ → α → ℝ := fun n a => max (-g a) (min (F n a) (g a)) with hT
  have hTm : ∀ n, AEStronglyMeasurable (T n) μ := fun n =>
    hg.aestronglyMeasurable.neg.sup ((hF n).inf hg.aestronglyMeasurable)
  have hTb : ∀ n, ∀ᵐ a ∂μ, ‖T n a‖ ≤ g a := fun n => by
    filter_upwards [hfg] with a ha
    have hg0 : 0 ≤ g a := (abs_nonneg _).trans ha
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hTlim : Tendsto (fun n => ∫ a, T n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g hTm hg hTb ?_
    filter_upwards [hFf, hfg] with a h1 h2
    have h := (tendsto_const_nhds (x := -g a)).max (h1.min (tendsto_const_nhds (x := g a)))
    rwa [min_eq_left (abs_le.1 h2).2, max_eq_right (abs_le.1 h2).1] at h
  have hFi : ∀ n, Integrable (F n) μ := fun n =>
    (hG n).mono' (hF n) (by simpa [Real.norm_eq_abs] using hFG n)
  have hTi : ∀ n, Integrable (T n) μ := fun n => hg.mono' (hTm n) (hTb n)
  have hdiff : Tendsto (fun n => ∫ a, F n a ∂μ - ∫ a, T n a ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hpos
    rw [← integral_sub (hFi n) (hTi n)]
    refine norm_integral_le_of_norm_le ((hG n).sub hg).pos_part ?_
    filter_upwards [hFG n, hfg] with a h1 h2
    have hg0 : 0 ≤ g a := (abs_nonneg _).trans h2
    rw [abs_le] at h1
    simp only [hT, Real.norm_eq_abs, abs_le]
    constructor <;> rcases min_cases (F n a) (g a) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      rcases max_cases (-g a) (F n a) with ⟨e', _⟩ | ⟨e', _⟩ <;>
      rcases max_cases (-g a) (g a) with ⟨e'', _⟩ | ⟨e'', _⟩ <;>
      simp only [e', e''] <;>
      linarith [le_max_left (G n a - g a) 0, le_max_right (G n a - g a) 0]
  simpa using hdiff.add hTlim

variable {X P H : Type*} [TopologicalSpace X] [NormedAddCommGroup P] [NormedAddCommGroup H]

/-- Convergence in the norm of exponent `k` gives convergence of the integral of the power. -/
theorem tendsto_integral_norm_pow {k : ℕ} (hk : 1 ≤ k) {u : ℕ → α → P} {v : α → P}
    (hu : ∀ n, MemLp (u n) k μ) (hv : MemLp v k μ)
    (h : Tendsto (fun n => eLpNorm (u n - v) k μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, ‖u n a‖ ^ k ∂μ) atTop (𝓝 (∫ a, ‖v a‖ ^ k ∂μ)) := by
  have hk' : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast hk
  have : Fact ((1 : ℝ≥0∞) ≤ (k : ℝ≥0∞)) := ⟨hk'⟩
  have hL : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 h
  have hn := (continuous_norm.tendsto _).comp hL
  simp only [Function.comp_def, Lp.norm_toLp] at hn
  have e : ∀ {w : α → P}, MemLp w k μ → ∫ a, ‖w a‖ ^ k ∂μ = (eLpNorm w k μ).toReal ^ k := by
    intro w hw
    have hnn : 0 ≤ ∫ a, ‖w a‖ ^ k ∂μ := integral_nonneg fun a => pow_nonneg (norm_nonneg _) k
    rw [hw.eLpNorm_eq_integral_rpow_norm (zero_lt_one.trans_le hk').ne' (by simp),
      ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
      Real.rpow_inv_natCast_pow hnn (by omega)]
  rw [e hv, funext fun n => e (hu n)]
  exact hn.pow k

/-- **Limits of integrals of quantities of second order.** -/
theorem tendsto_integral_of_growth [IsFiniteMeasure μ] {F : α → X → P → H → ℝ} {C : ℝ}
    {x : ℕ → α → X} {x₀ : α → X} {p : ℕ → α → P} {p₀ : α → P} {q : ℕ → α → H} {q₀ : α → H}
    (hx : ∀ᵐ a ∂μ, Tendsto (fun n => x n a) atTop (𝓝 (x₀ a)))
    (hp₀ : MemLp p₀ 4 μ) (hp : ∀ n, MemLp (p n) 4 μ)
    (hpl : Tendsto (fun n => eLpNorm (p n - p₀) 4 μ) atTop (𝓝 0))
    (hq₀ : MemLp q₀ 2 μ) (hq : ∀ n, MemLp (q n) 2 μ)
    (hql : Tendsto (fun n => eLpNorm (q n - q₀) 2 μ) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (fun a => F a (x n a) (p n a) (q n a)) μ)
    (hc : ∀ᵐ a ∂μ, ContinuousAt (fun z : X × P × H => F a z.1 z.2.1 z.2.2) (x₀ a, p₀ a, q₀ a))
    (hb : ∀ n, ∀ᵐ a ∂μ, |F a (x n a) (p n a) (q n a)| ≤
      C * (1 + ‖p n a‖ ^ 4 + ‖q n a‖ ^ 2)) :
    Integrable (fun a => F a (x₀ a) (p₀ a) (q₀ a)) μ ∧
      Tendsto (fun n => ∫ a, F a (x n a) (p n a) (q n a) ∂μ) atTop
        (𝓝 (∫ a, F a (x₀ a) (p₀ a) (q₀ a) ∂μ)) := by
  set B : (α → P) → (α → H) → α → ℝ := fun u w a => C * (1 + ‖u a‖ ^ 4 + ‖w a‖ ^ 2) with hB
  have h4 : ∀ {u : α → P}, MemLp u 4 μ → Integrable (fun a => ‖u a‖ ^ 4) μ := fun hu =>
    hu.integrable_norm_pow (p := 4) (by norm_num)
  have h2 : ∀ {w : α → H}, MemLp w 2 μ → Integrable (fun a => ‖w a‖ ^ 2) μ := fun hw =>
    hw.integrable_norm_pow (p := 2) (by norm_num)
  have hBi : ∀ {u w}, MemLp u 4 μ → MemLp w 2 μ → Integrable (B u w) μ := fun hu hw =>
    (((integrable_const 1).add (h4 hu)).add (h2 hw)).const_mul C
  have hBval : ∀ {u w}, MemLp u 4 μ → MemLp w 2 μ → ∫ a, B u w a ∂μ =
      C * ((∫ _, (1 : ℝ) ∂μ) + (∫ a, ‖u a‖ ^ 4 ∂μ) + ∫ a, ‖w a‖ ^ 2 ∂μ) := fun {u w} hu hw => by
    rw [hB, integral_const_mul, ← integral_add (integrable_const 1) (h4 hu),
      ← integral_add (f := fun a => 1 + ‖u a‖ ^ 4) ((integrable_const 1).add (h4 hu)) (h2 hw)]
  -- every subsequence has a further one that converges almost everywhere
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      Integrable (fun a => F a (x₀ a) (p₀ a) (q₀ a)) μ ∧
      Tendsto (fun k => ∫ a, F a (x (ns (ms k)) a) (p (ns (ms k)) a) (q (ns (ms k)) a) ∂μ) atTop
        (𝓝 (∫ a, F a (x₀ a) (p₀ a) (q₀ a) ∂μ)) := by
    intro ns hns
    obtain ⟨m₁, hm₁, hp1⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => (hp (ns n)).aestronglyMeasurable) hp₀.aestronglyMeasurable
      (hpl.comp hns)).exists_seq_tendsto_ae
    obtain ⟨m₂, hm₂, hq1⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => (hq (ns (m₁ n))).aestronglyMeasurable) hq₀.aestronglyMeasurable
      ((hql.comp hns).comp hm₁.tendsto_atTop)).exists_seq_tendsto_ae
    have hT : Tendsto (fun k => ns (m₁ (m₂ k))) atTop atTop :=
      hns.comp (hm₁.tendsto_atTop.comp hm₂.tendsto_atTop)
    refine ⟨fun k => m₁ (m₂ k), ?_⟩
    refine tendsto_integral_of_varying_bound (G := fun k => B (p (ns (m₁ (m₂ k))))
      (q (ns (m₁ (m₂ k))))) (g := B p₀ q₀) (fun k => hm _) (fun k => hBi (hp _) (hq _))
      (hBi hp₀ hq₀) (fun k => hb _) ?_ ?_ ?_
    · filter_upwards [hx, hp1, hq1, hc] with a h1 h2 h3 h4
      exact h4.tendsto.comp ((h1.comp hT).prodMk_nhds
        ((h2.comp hm₂.tendsto_atTop).prodMk_nhds h3))
    · filter_upwards [hp1, hq1] with a h2 h3
      exact ((tendsto_const_nhds.add ((h2.comp hm₂.tendsto_atTop).norm.pow 4)).add
        (h3.norm.pow 2)).const_mul C
    · simp only [hBval (hp _) (hq _), hBval hp₀ hq₀]
      exact ((tendsto_const_nhds.add ((tendsto_integral_norm_pow (k := 4) (by norm_num) hp hp₀
        hpl).comp hT)).add ((tendsto_integral_norm_pow (k := 2) (by norm_num) hq hq₀
        hql).comp hT)).const_mul C
  refine ⟨(key id tendsto_id).choose_spec.1, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨ms, -, h⟩ := key ns hns
  exact ⟨ms, h⟩

end Riemannian.Width
