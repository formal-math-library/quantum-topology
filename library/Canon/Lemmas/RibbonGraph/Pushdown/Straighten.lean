/-
Straightening a leg in coordinates near its base.
-/
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Straightening a leg near its base

A curve in space leaves the point `(0, x, l)` with a velocity whose first coordinate vanishes and
whose third does not, and its framing has a positive first coordinate there. On a short enough
window the curve is deformed, keeping its third coordinate, so that in the middle of the window
it is the line of first coordinates `(0, x)` framed by the first coordinate direction; during
the deformation the framing stays independent of the velocity and on the front side.

## Main definitions

* `RibbonGraphB.Pushdown.straightWeight`: the cut-off of the window.
* `RibbonGraphB.Pushdown.straightPoint`, `RibbonGraphB.Pushdown.straightFrame`: the deformed
  curve and framing.

## Main results

* `RibbonGraphB.Pushdown.exists_straightWindow`: short windows work.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.Pushdown

/-- The cut-off of the window of radius `ρ` around `s₀`: one up to half of the radius and zero
from three quarters of it on. -/
def straightWeight (s₀ ρ s : ℝ) : ℝ :=
  plateau (1 / 4) (-1 / 2) (1 / 2) ((s - s₀) / ρ)

/-- The point `p` moved by the weight `w` towards the point of the same height on the line of
first coordinates `(0, x)`. -/
def straightPoint (x w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - w) * p.1, x + (1 - w) * (p.2.1 - x), p.2.2)

/-- The vector `v` moved by the weight `w` towards the first basis vector. -/
def straightFrame (w : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - w) * v.1 + w, (1 - w) * v.2.1, (1 - w) * v.2.2)

/-- The cut-off is smooth. -/
theorem contDiff_straightWeight (s₀ ρ : ℝ) : ContDiff ℝ ∞ (straightWeight s₀ ρ) :=
  (contDiff_plateau _ _ _).comp ((contDiff_id.sub contDiff_const).div_const ρ)

/-- The cut-off lies in `[0, 1]`. -/
theorem straightWeight_mem (s₀ ρ s : ℝ) : straightWeight s₀ ρ s ∈ Icc (0 : ℝ) 1 :=
  ⟨plateau_nonneg _ _ _ _, plateau_le_one _ _ _ _⟩

/-- The cut-off is one near the middle of the window. -/
theorem straightWeight_eq_one {s₀ ρ s : ℝ} (hρ : 0 < ρ) (h : |s - s₀| ≤ ρ / 2) :
    straightWeight s₀ ρ s = 1 := by
  rw [abs_le] at h
  refine plateau_eq_one (by norm_num) ?_ ?_
  · rw [le_div_iff₀ hρ]; linarith
  · rw [div_le_iff₀ hρ]; linarith

/-- The cut-off vanishes near and beyond the ends of the window. -/
theorem straightWeight_eq_zero {s₀ ρ s : ℝ} (hρ : 0 < ρ) (h : 3 * ρ / 4 ≤ |s - s₀|) :
    straightWeight s₀ ρ s = 0 := by
  refine plateau_eq_zero (by norm_num) ?_
  rcases le_abs.1 h with h | h
  · exact Or.inr (by rw [le_div_iff₀ hρ]; linarith)
  · exact Or.inl (by rw [div_le_iff₀ hρ]; linarith)

/-- The derivative of the cut-off is at most a constant over the radius. -/
theorem exists_forall_abs_deriv_straightWeight_le :
    ∃ K, 0 ≤ K ∧ ∀ s₀ ρ s, 0 < ρ → |deriv (straightWeight s₀ ρ) s| ≤ K / ρ := by
  have hp : ContDiff ℝ ∞ (plateau (1 / 4) (-1 / 2) (1 / 2)) := contDiff_plateau _ _ _
  have hsupp : HasCompactSupport (deriv (plateau (1 / 4) (-1 / 2) (1 / 2))) := by
    refine HasCompactSupport.deriv (HasCompactSupport.intro isCompact_Icc
      (K := Icc (-3 / 4 : ℝ) (3 / 4)) fun t ht => plateau_eq_zero (by norm_num) ?_)
    rcases not_and_or.1 ht with h | h
    · exact Or.inl (by linarith [not_le.1 h])
    · exact Or.inr (by linarith [not_le.1 h])
  obtain ⟨K, hK⟩ := hsupp.exists_bound_of_continuous (hp.continuous_deriv (by simp))
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun s₀ ρ s hρ => ?_⟩
  have hd : HasDerivAt (straightWeight s₀ ρ)
      (deriv (plateau (1 / 4) (-1 / 2) (1 / 2)) ((s - s₀) / ρ) * (1 / ρ)) s :=
    ((hp.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id s).sub_const s₀).div_const ρ)
  rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.2 hρ), mul_one_div]
  exact div_le_div_of_nonneg_right (by simpa using hK ((s - s₀) / ρ)) hρ.le

/-- The deformed curve at a smooth weight has the obvious velocity. -/
theorem hasDerivAt_straightPoint {g : ℝ → ℝ × ℝ × ℝ} {w : ℝ → ℝ} {x s : ℝ} {g' : ℝ × ℝ × ℝ}
    {w' : ℝ} (hg : HasDerivAt g g' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun t => straightPoint x (w t) (g t))
      (-w' * (g s).1 + (1 - w s) * g'.1,
        -w' * ((g s).2.1 - x) + (1 - w s) * g'.2.1, g'.2.2) s := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hg
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hg
  have h3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hg
  exact ((hw.const_sub 1).mul h1).prodMk
    ((((hw.const_sub 1).mul (h2.sub_const x)).const_add x).prodMk h3)

/-- A convex combination of numbers that are at least `m` is at least `m`. -/
theorem le_straight_combination {w m t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hm : m ≤ 1) (ht : m ≤ t) :
    m ≤ (1 - w) * t + w := by
  nlinarith

/-- A velocity with a small first and a large third coordinate is independent of a framing vector
with a positive first and a bounded third coordinate. -/
theorem linearIndependent_pair_of_small {v N : ℝ × ℝ × ℝ} {A β m M : ℝ} (hv1 : |v.1| ≤ A)
    (hv3 : β ≤ |v.2.2|) (hm : 0 < m) (hN1 : m ≤ N.1) (hN3 : |N.2.2| ≤ M) (h : A * M < β * m) :
    LinearIndependent ℝ ![v, N] := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hv1
  have hM : 0 ≤ M := (abs_nonneg _).trans hN3
  have hβ : 0 < β := by
    by_contra hcon
    nlinarith [mul_nonneg hA hM]
  rw [LinearIndependent.pair_iff]
  intro p q hpq
  have h1 : p * v.1 + q * N.1 = 0 := by simpa using congrArg Prod.fst hpq
  have h3 : p * v.2.2 + q * N.2.2 = 0 := by
    simpa using congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpq
  have hv30 : v.2.2 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv3; linarith
  have hq : q = 0 := by
    by_contra hq
    have e : v.2.2 * N.1 = v.1 * N.2.2 :=
      mul_left_cancel₀ hq (by linear_combination v.2.2 * h1 - v.1 * h3)
    have l1 : β * m ≤ |v.2.2| * |N.1| :=
      mul_le_mul hv3 (hN1.trans (le_abs_self _)) hm.le (abs_nonneg _)
    have l2 : |v.1| * |N.2.2| ≤ A * M := mul_le_mul hv1 hN3 (abs_nonneg _) hA
    rw [← abs_mul, e, abs_mul] at l1
    linarith
  rw [hq, zero_mul, add_zero] at h3
  exact ⟨(mul_eq_zero.1 h3).resolve_right hv30, hq⟩

/-- **Short windows straighten a leg.** Let `g` and `μ` be smooth near `s₀`, with `g s₀` the
point `(0, x, l)`, the velocity there `(0, a, c)` with `c ≠ 0`, and the first coordinate of
`μ s₀` positive. For every positive `ε`, on all short windows and at all stages `u` of the
deformation, the curve stays within `ε` of `(0, x, l)`, its third coordinate runs in the
direction of `c`, and the framing keeps a positive first coordinate and is independent of the
velocity. -/
theorem exists_straightWindow {g μ : ℝ → ℝ × ℝ × ℝ} {s₀ ρ₁ x l a c : ℝ} (hρ₁ : 0 < ρ₁)
    (hg : ContDiffOn ℝ ∞ g (Metric.ball s₀ ρ₁)) (hμ : ContDiffOn ℝ ∞ μ (Metric.ball s₀ ρ₁))
    (hg0 : g s₀ = (0, x, l)) (hg1 : deriv g s₀ = (0, a, c)) (hc : c ≠ 0) (hμ0 : 0 < (μ s₀).1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀, 0 < ρ₀ ∧ ρ₀ < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Metric.closedBall s₀ ρ,
        dist (straightPoint x (u * straightWeight s₀ ρ s) (g s)) (0, x, l) < ε ∧
        0 < c * deriv (fun t => (g t).2.2) s ∧
        0 < (straightFrame (u * straightWeight s₀ ρ s) (μ s)).1 ∧
        LinearIndependent ℝ
          ![deriv (fun t => straightPoint x (u * straightWeight s₀ ρ t) (g t)) s,
            straightFrame (u * straightWeight s₀ ρ s) (μ s)] := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_deriv_straightWeight_le
  set m := min (μ s₀).1 1 / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hμ0 one_pos)
  set M := |(μ s₀).2.2| + 1 with hM
  have hM0 : 0 < M := by positivity
  set β := |c| / 2 with hβ
  have hβ0 : 0 < β := half_pos (abs_pos.2 hc)
  -- the bound on the first coordinate of the velocity
  set εv := m * β / (M * (K + 1)) / 2 with hεv
  have hεv0 : 0 < εv := by positivity
  have hgd : ContinuousOn (deriv g) (Metric.ball s₀ ρ₁) :=
    hg.continuousOn_deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hmem : Metric.ball s₀ ρ₁ ∈ 𝓝 s₀ := Metric.ball_mem_nhds _ hρ₁
  have hga : ContinuousAt g s₀ := hg.continuousOn.continuousAt hmem
  have hgda : ContinuousAt (deriv g) s₀ := hgd.continuousAt hmem
  have hμa : ContinuousAt μ s₀ := hμ.continuousOn.continuousAt hmem
  have e1 : ∀ᶠ s in 𝓝 s₀, dist (g s) (0, x, l) < ε := by
    have := Metric.tendsto_nhds.1 hga ε hε
    rwa [hg0] at this
  have e2 : ∀ᶠ s in 𝓝 s₀, |(deriv g s).1| < εv := by
    have := (continuousAt_fst.comp hgda).abs.tendsto
    refine this.eventually (eventually_lt_nhds ?_)
    simpa [hg1] using hεv0
  have e3 : ∀ᶠ s in 𝓝 s₀, β * |c| < c * (deriv g s).2.2 := by
    refine (continuousAt_const.mul
      (continuousAt_snd.comp (continuousAt_snd.comp hgda))).tendsto.eventually
      (eventually_gt_nhds ?_)
    simp only [Pi.mul_apply, Function.comp_apply, hg1, hβ]
    nlinarith [abs_pos.2 hc, abs_mul_abs_self c]
  have e4 : ∀ᶠ s in 𝓝 s₀, m < (μ s).1 := by
    refine (continuousAt_fst.comp hμa).tendsto.eventually (eventually_gt_nhds ?_)
    simp only [Function.comp_apply, hm]
    linarith [min_le_left (μ s₀).1 1]
  have e5 : ∀ᶠ s in 𝓝 s₀, |(μ s).2.2| < M := by
    refine (continuousAt_snd.comp (continuousAt_snd.comp hμa)).abs.tendsto.eventually
      (eventually_lt_nhds ?_)
    simp [hM]
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1
    (((e1.and e2).and (e3.and (e4.and e5))).and hmem)
  refine ⟨min (δ / 2) (ρ₁ / 2), by positivity, (min_le_right _ _).trans_lt (by linarith),
    fun ρ hρ hle u hu s hs => ?_⟩
  have hball : ∀ t ∈ Metric.closedBall s₀ ρ, dist t s₀ < δ := fun t ht =>
    lt_of_le_of_lt (Metric.mem_closedBall.1 ht |>.trans (hle.trans (min_le_left _ _))) (by linarith)
  obtain ⟨⟨⟨hd1, hd2⟩, hd3, hd4, hd5⟩, hsb⟩ := hall (hball s hs)
  have hdiff : ∀ t ∈ Metric.closedBall s₀ ρ, HasDerivAt g (deriv g t) t := fun t ht =>
    (((hg.differentiableOn (by simp)) t (hall (hball t ht)).2).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hall (hball t ht)).2)).hasDerivAt
  -- the first coordinate is small to first order
  have hx1 : |(g s).1| ≤ εv * ρ := by
    have h := (convex_closedBall s₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (g t).1) (f' := fun t => (deriv g t).1) (C := εv)
      (fun t ht => ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hdiff t ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact ((hall (hball t ht)).1.1.2).le)
      (Metric.mem_closedBall_self hρ.le) hs
    simp only [hg0, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by
      rw [← Real.dist_eq]; exact Metric.mem_closedBall.1 hs) hεv0.le)
  set w := u * straightWeight s₀ ρ s with hw
  have hw0 : 0 ≤ w := mul_nonneg hu.1 (straightWeight_mem _ _ _).1
  have hw1 : w ≤ 1 := mul_le_one₀ hu.2 (straightWeight_mem _ _ _).1 (straightWeight_mem _ _ _).2
  have hwd : HasDerivAt (fun t => u * straightWeight s₀ ρ t)
      (u * deriv (straightWeight s₀ ρ) s) s :=
    (((contDiff_straightWeight s₀ ρ).differentiable (by simp)) s).hasDerivAt.const_mul u
  set w' := u * deriv (straightWeight s₀ ρ) s with hw'
  have hw'b : |w'| ≤ K / ρ := by
    rw [hw', abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hK s₀ ρ s hρ)
  have hG := hasDerivAt_straightPoint (x := x) (hdiff s hs) hwd
  have hz : HasDerivAt (fun t => (g t).2.2) (deriv g s).2.2 s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s (hdiff s hs)
  have hN1 : m ≤ (straightFrame w (μ s)).1 := by
    simp only [straightFrame]
    exact le_straight_combination hw0 hw1 (by linarith [min_le_right (μ s₀).1 1, hm]) hd4.le
  refine ⟨?_, ?_, hm0.trans_le hN1, ?_⟩
  · rw [straightPoint, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq] at hd1
    obtain ⟨h1, h2, h3⟩ := hd1
    refine ⟨?_, ?_, h3⟩
    · rw [sub_zero] at h1 ⊢
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hw0)).trans_lt h1
    · rw [show x + (1 - w) * ((g s).2.1 - x) - x = (1 - w) * ((g s).2.1 - x) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hw0)).trans_lt h2
  · rw [hz.deriv]
    exact lt_of_le_of_lt (mul_nonneg hβ0.le (abs_nonneg c)) hd3
  · rw [hG.deriv]
    set v := (-w' * (g s).1 + (1 - w) * (deriv g s).1,
      -w' * ((g s).2.1 - x) + (1 - w) * (deriv g s).2.1, (deriv g s).2.2) with hv
    set N := straightFrame w (μ s) with hN
    have hv1 : |v.1| ≤ εv * (K + 1) := by
      have t1 : |(-w') * (g s).1| ≤ K / ρ * (εv * ρ) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul hw'b hx1 (abs_nonneg _) (by positivity)
      have t2 : |(1 - w) * (deriv g s).1| ≤ εv := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hw0)).trans hd2.le
      refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq ?_)
      field_simp
    have hv3 : β ≤ |v.2.2| := by
      simp only [hv]
      have h' : β * |c| < |c| * |(deriv g s).2.2| := hd3.trans_le
        ((le_abs_self _).trans_eq (abs_mul _ _))
      exact (lt_of_mul_lt_mul_left ((mul_comm _ _).trans_lt h') (abs_nonneg c)).le
    have hN3 : |N.2.2| ≤ M := by
      simp only [hN, straightFrame, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hw0)).trans hd5.le
    exact linearIndependent_pair_of_small hv1 hv3 hm0 hN1 hN3 (by
      rw [hεv, show m * β / (M * (K + 1)) / 2 * (K + 1) * M = m * β / 2 by field_simp]
      linarith [mul_pos hm0 hβ0, mul_comm m β])

end RibbonGraphB.Pushdown

end
