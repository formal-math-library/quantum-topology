/-
Composition of a function of moderate growth with a map that meets the boundary flatly.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Flat composition

Let `Φ (u, t)` be smooth where all the heights `t i` are positive, with derivatives growing at
most like products of powers of `1 / t i`, each derivative in `t i` costing one power of `1 / t i`
and those in `u` none.  Let the `g i` be nonnegative smooth functions, each with all derivatives
bounded by `g i ^ (1 - δ)` for every `0 < δ`.  Then `m • Φ (φ, g)`, continued by zero where some
`g i` vanishes, is smooth as soon as `m` decays faster in each `g i` than `Φ` grows in `1 / t i`.
So the pull-back of a form of moderate growth by a map which meets the faces flatly is smooth, and
no smoothness up to the faces is needed.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.HasOrder U r k Φ`: growth of order `k`, with `r`
  derivatives.
* `QuantisationTheory.BVBFV.SeamRegularisation.Decays g V r l m`: decay of order `l` in `g`.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsFlat V f`: the property of the `g i`.
* `QuantisationTheory.BVBFV.SeamRegularisation.flatComp`: the continuation by zero.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contDiffOn_flatComp`: it is smooth.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- `Φ` and its first `r` derivatives grow at most like products of powers of `1 / t i` near
`U × {0}`: `Φ` like the powers `k`, with one more for each derivative in that height. -/
def HasOrder (U : Set X) : ℕ → (ι → ℝ) → (X × (ι → ℝ) → W) → Prop
  | 0, k, Φ => ∀ x ∈ U, ∀ b : ℝ, ∃ C : ℝ,
      ∀ᶠ u in 𝓝 x, ∀ t : ι → ℝ, (∀ i, t i ∈ Ioc 0 b) → ‖Φ (u, t)‖ ≤ C * ∏ i, t i ^ (-k i)
  | r + 1, k, Φ => HasOrder U 0 k Φ ∧ (∀ v, HasOrder U r k fun p => fderiv ℝ Φ p (v, 0)) ∧
      ∀ j, HasOrder U r (k + Pi.single j 1) fun p => fderiv ℝ Φ p (0, Pi.single j 1)

/-- `m` and its first `r` derivatives are bounded by all products of powers of the `g i` less
than `l`. -/
def Decays (g : ι → E → ℝ) (V : Set E) : ℕ → (ι → ℝ) → (E → ℝ) → Prop
  | 0, l, m => ∀ y ∈ V, ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, ∀ᶠ z in 𝓝 y, (∀ i, 0 < g i z) → |m z| ≤ C * ∏ i, g i z ^ (l i - δ)
  | r + 1, l, m => Decays g V 0 l m ∧ ∀ v, Decays g V r l fun z => fderiv ℝ m z v

/-- `f` is smooth and nonnegative, and all its derivatives are bounded by every power of `f` less
than one where it is positive. -/
def IsFlat (V : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f V ∧ (∀ z ∈ V, 0 ≤ f z) ∧ ∀ r, Decays (fun _ : Unit => f) V r 1 f

/-- `m • Φ (φ, g)` where every `g i` is positive, and zero elsewhere. -/
def flatComp (Φ : X × (ι → ℝ) → W) (φ : E → X) (g : ι → E → ℝ) (m : E → ℝ) (z : E) : W :=
  if ∀ i, 0 < g i z then m z • Φ (φ z, fun i => g i z) else 0

variable {U : Set X} {V : Set E} {g : ι → E → ℝ} {m m' : E → ℝ} {φ : E → X} {r : ℕ}
  {k l l' : ι → ℝ} {Φ : X × (ι → ℝ) → W}

omit [DecidableEq ι] in
theorem decays_zero : Decays g V 0 l m ↔ ∀ y ∈ V, ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, (∀ i, 0 < g i z) → |m z| ≤ C * ∏ i, g i z ^ (l i - δ) :=
  iff_of_eq (by rw [Decays])

omit [DecidableEq ι] in
theorem decays_succ : Decays g V (r + 1) l m ↔
    Decays g V 0 l m ∧ ∀ v, Decays g V r l fun z => fderiv ℝ m z v :=
  iff_of_eq (by conv_lhs => rw [Decays])

theorem hasOrder_zero : HasOrder U 0 k Φ ↔ ∀ x ∈ U, ∀ b : ℝ, ∃ C : ℝ,
    ∀ᶠ u in 𝓝 x, ∀ t : ι → ℝ, (∀ i, t i ∈ Ioc 0 b) → ‖Φ (u, t)‖ ≤ C * ∏ i, t i ^ (-k i) :=
  iff_of_eq (by rw [HasOrder])

theorem hasOrder_succ : HasOrder U (r + 1) k Φ ↔ HasOrder U 0 k Φ ∧
    (∀ v, HasOrder U r k fun p => fderiv ℝ Φ p (v, 0)) ∧
      ∀ j, HasOrder U r (k + Pi.single j 1) fun p => fderiv ℝ Φ p (0, Pi.single j 1) :=
  iff_of_eq (by conv_lhs => rw [HasOrder])

theorem HasOrder.of_succ : ∀ {r k} {Φ : X × (ι → ℝ) → W}, HasOrder U (r + 1) k Φ →
    HasOrder U r k Φ
  | 0, _, _, h => (hasOrder_succ.1 h).1
  | _ + 1, _, _, h => hasOrder_succ.2 ⟨(hasOrder_succ.1 h).1,
      fun v => HasOrder.of_succ ((hasOrder_succ.1 h).2.1 v),
      fun j => HasOrder.of_succ ((hasOrder_succ.1 h).2.2 j)⟩

theorem HasOrder.zero : ∀ {r k} {Φ : X × (ι → ℝ) → W}, HasOrder U r k Φ → HasOrder U 0 k Φ
  | 0, _, _, h => h
  | _ + 1, _, _, h => (hasOrder_succ.1 h).1

omit [DecidableEq ι] in
theorem Decays.zero : ∀ {r l} {m : E → ℝ}, Decays g V r l m → Decays g V 0 l m
  | 0, _, _, h => h
  | _ + 1, _, _, h => (decays_succ.1 h).1

omit [DecidableEq ι] in
theorem Decays.of_succ : ∀ {r l} {m : E → ℝ}, Decays g V (r + 1) l m → Decays g V r l m
  | 0, _, _, h => (decays_succ.1 h).1
  | _ + 1, _, _, h => decays_succ.2
      ⟨(decays_succ.1 h).1, fun v => ((decays_succ.1 h).2 v).of_succ⟩

omit [DecidableEq ι] in
theorem Decays.congr (hV : IsOpen V) :
    ∀ {r l} {m m' : E → ℝ}, Decays g V r l m → EqOn m m' V → Decays g V r l m'
  | 0, _, _, _, h, he => decays_zero.2 fun y hy δ hδ => by
    obtain ⟨C, hC⟩ := decays_zero.1 h y hy δ hδ
    exact ⟨C, (hC.and (hV.eventually_mem hy)).mono fun z hz hpos => he hz.2 ▸ hz.1 hpos⟩
  | r + 1, _, _, _, h, he => decays_succ.2 ⟨Decays.congr hV (decays_succ.1 h).1 he,
      fun v => Decays.congr hV ((decays_succ.1 h).2 v) fun z hz => by
        simp only [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV.mem_nhds hz) he)]⟩

omit [DecidableEq ι] in
theorem Decays.add (hV : IsOpen V) : ∀ {r l} {m m' : E → ℝ}, ContDiffOn ℝ ∞ m V →
    ContDiffOn ℝ ∞ m' V → Decays g V r l m → Decays g V r l m' → Decays g V r l (m + m')
  | 0, _, _, _, _, _, h, h' => decays_zero.2 fun y hy δ hδ => by
    obtain ⟨C, hC⟩ := decays_zero.1 h y hy δ hδ
    obtain ⟨C', hC'⟩ := decays_zero.1 h' y hy δ hδ
    refine ⟨C + C', (hC.and hC').mono fun z hz hpos => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hz.1 hpos) (hz.2 hpos))
  | r + 1, l, m, m', hm, hm', h, h' => by
    rw [decays_succ] at h h' ⊢
    refine ⟨Decays.add hV hm hm' h.1 h'.1, fun v => ?_⟩
    have hd : ∀ {a : E → ℝ}, ContDiffOn ℝ ∞ a V → ContDiffOn ℝ ∞ (fun z => fderiv ℝ a z v) V :=
      fun ha => (ha.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const
    refine (Decays.add hV (hd hm) (hd hm') (h.2 v) (h'.2 v)).congr hV fun z hz => ?_
    simp [fderiv_add ((hm.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
      ((hm'.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))]

omit [DecidableEq ι] in
/-- A product decays with the sum of the orders. -/
theorem Decays.mul (hV : IsOpen V) : ∀ {r l l'} {m m' : E → ℝ}, ContDiffOn ℝ ∞ m V →
    ContDiffOn ℝ ∞ m' V → Decays g V r l m → Decays g V r l' m' →
      Decays g V r (l + l') (m * m')
  | 0, l, l', m, m', _, _, h, h' => decays_zero.2 fun y hy δ hδ => by
    obtain ⟨C, hC⟩ := decays_zero.1 h y hy (δ / 2) (half_pos hδ)
    obtain ⟨C', hC'⟩ := decays_zero.1 h' y hy (δ / 2) (half_pos hδ)
    refine ⟨C * C', (hC.and hC').mono fun z hz hpos => ?_⟩
    rw [Pi.mul_apply, abs_mul,
      show (∏ i, g i z ^ ((l + l') i - δ)) =
          (∏ i, g i z ^ (l i - δ / 2)) * ∏ i, g i z ^ (l' i - δ / 2) by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_add (hpos i), Pi.add_apply]
        ring_nf,
      mul_mul_mul_comm]
    exact mul_le_mul (hz.1 hpos) (hz.2 hpos) (abs_nonneg _) ((abs_nonneg _).trans (hz.1 hpos))
  | r + 1, l, l', m, m', hm, hm', h, h' => by
    refine decays_succ.2 ⟨Decays.mul hV hm hm' h.zero h'.zero, fun v => ?_⟩
    have hd : ∀ {a : E → ℝ}, ContDiffOn ℝ ∞ a V → ContDiffOn ℝ ∞ (fun z => fderiv ℝ a z v) V :=
      fun ha => (ha.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const
    refine ((Decays.mul hV (hd hm) hm' ((decays_succ.1 h).2 v) h'.of_succ).add hV ((hd hm).mul hm')
      (hm.mul (hd hm')) (Decays.mul hV hm (hd hm') h.of_succ ((decays_succ.1 h').2 v))).congr hV
      fun z hz => ?_
    simp only [Pi.add_apply, fderiv_mul
      ((hm.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
      ((hm'.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)), add_apply,
      _root_.smul_apply, smul_eq_mul]
    ring

omit [DecidableEq ι] in
/-- A smooth function decays of order zero. -/
theorem decays_of_contDiffOn (hV : IsOpen V) (hg : ∀ i, ContinuousOn (g i) V) :
    ∀ {r} {m : E → ℝ}, ContDiffOn ℝ ∞ m V → Decays g V r 0 m
  | 0, m, hm => decays_zero.2 fun y hy δ hδ => by
    refine ⟨(|m y| + 1) * ∏ i, (|g i y| + 1) ^ δ, ?_⟩
    have h1 := (hm.continuousOn.continuousAt (hV.mem_nhds hy)).abs.eventually
      (gt_mem_nhds (lt_add_one |m y|))
    have h2 := eventually_all.2 fun i => ((hg i).continuousAt (hV.mem_nhds hy)).abs.eventually
      (gt_mem_nhds (lt_add_one |g i y|))
    refine (h1.and h2).mono fun z hz hpos => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine hz.1.le.trans (le_mul_of_one_le_right (by positivity)
      (Finset.one_le_prod fun i _ => ?_))
    rw [Pi.zero_apply, zero_sub, Real.rpow_neg (hpos i).le, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos (hpos i) δ)]
    exact Real.rpow_le_rpow (hpos i).le ((le_abs_self _).trans (hz.2 i).le) hδ.le
  | r + 1, m, hm => decays_succ.2 ⟨decays_of_contDiffOn hV hg hm, fun v =>
      decays_of_contDiffOn hV hg ((hm.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const)⟩

/-- Decay in one of the functions is decay in all of them. -/
theorem Decays.single (hV : IsOpen V) (hg : ∀ i, ContinuousOn (g i) V) (j : ι) :
    ∀ {r} {a : ℝ} {m : E → ℝ}, Decays (fun _ : Unit => g j) V r (fun _ => a) m →
      Decays g V r (Pi.single j a) m
  | 0, a, m, h => decays_zero.2 fun y hy δ hδ => by
    obtain ⟨C, hC⟩ := decays_zero.1 h y hy δ hδ
    refine ⟨|C| * ∏ i, (|g i y| + 1) ^ δ, ?_⟩
    have h2 := eventually_all.2 fun i => ((hg i).continuousAt (hV.mem_nhds hy)).abs.eventually
      (gt_mem_nhds (lt_add_one |g i y|))
    refine (hC.and h2).mono fun z hz hpos => ?_
    have h3 := hz.1 fun _ => hpos j
    rw [Finset.univ_unique, Finset.prod_singleton] at h3
    refine h3.trans ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul (le_abs_self C) ?_ (Real.rpow_nonneg (hpos j).le _) (abs_nonneg C)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [Pi.single_eq_same]
    refine (le_mul_of_one_le_left (Real.rpow_nonneg (hpos j).le _)
      (Real.one_le_rpow (le_add_of_nonneg_left (abs_nonneg (g j y))) hδ.le)).trans
      (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (hpos j).le _)) (Finset.one_le_prod fun i hi => ?_))
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), zero_sub, Real.rpow_neg (hpos i).le,
      ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (hpos i) δ)]
    exact Real.rpow_le_rpow (hpos i).le ((le_abs_self _).trans (hz.2 i).le) hδ.le
  | r + 1, a, m, h => decays_succ.2 ⟨Decays.single hV hg j (decays_succ.1 h).1,
      fun v => Decays.single hV hg j ((decays_succ.1 h).2 v)⟩

variable [FiniteDimensional ℝ E]

/-- **A flat function vanishes to every order at its zeros.** -/
theorem IsFlat.exists_rpow_le_sq {f : E → ℝ} (hV : IsOpen V) (hf : IsFlat V f) {y : E}
    (hy : y ∈ V) (hy0 : f y = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, 0 < f z → f z ^ ρ ≤ C * ‖z - y‖ ^ 2 := by
  wlog hρ2 : ρ ≤ 2 generalizing ρ
  · obtain ⟨C, hC⟩ := this two_pos le_rfl
    refine ⟨C, ?_⟩
    filter_upwards [hC, (hf.1.continuousOn.continuousAt (hV.mem_nhds hy)).eventually
      (gt_mem_nhds (hy0.trans_lt one_pos))] with z hz hz1 hpos
    exact (Real.rpow_le_rpow_of_exponent_ge hpos hz1.le (not_le.1 hρ2).le).trans (hz hpos)
  set b := finBasis ℝ E
  choose c hc using fun i =>
    decays_zero.1 ((decays_succ.1 (hf.2.2 1)).2 (b i)) y hy (ρ / 2) (half_pos hρ)
  obtain ⟨K, hK0, hK⟩ := b.exists_opNorm_le (𝕜 := ℝ) (F := ℝ)
  set c₀ := ∑ i, |c i|
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hV.mem_nhds hy) (eventually_all.2 hc))
  refine ⟨(K * c₀) ^ 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y hR] with z hz hfz
  set d := ‖z - y‖ with hd
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  clear_value d
  have hsub : Metric.closedBall y d ⊆ Metric.ball y R :=
    Metric.closedBall_subset_ball (by rwa [hd, ← dist_eq_norm])
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall y d).exists_isMaxOn
    ⟨y, Metric.mem_closedBall_self hd0⟩
    (hf.1.continuousOn.mono (hsub.trans (hball.trans inter_subset_left)))
  have hzm : f z ≤ f p := hmax (Metric.mem_closedBall.2 (by rw [hd, dist_eq_norm]))
  have hfp : 0 < f p := hfz.trans_le hzm
  have hda : ∀ w ∈ Metric.closedBall y d, DifferentiableAt ℝ f w := fun w hw =>
    (hf.1.contDiffAt (hV.mem_nhds (hball (hsub hw)).1)).differentiableAt (by simp)
  have hbd : ∀ w ∈ Metric.closedBall y d, ‖fderiv ℝ f w‖ ≤ K * (c₀ * f p ^ (1 - ρ / 2)) := by
    intro w hw
    have hwV := hball (hsub hw)
    refine hK (mul_nonneg hc₀ (Real.rpow_nonneg hfp.le _)) fun i => ?_
    rcases (hf.2.1 w hwV.1).eq_or_lt with h0 | h0
    · have hmin : IsLocalMin f w := eventually_of_mem (hV.mem_nhds hwV.1) fun w' hw' =>
        h0.symm.trans_le (hf.2.1 w' hw')
      rw [hmin.fderiv_eq_zero]
      simpa using mul_nonneg hc₀ (Real.rpow_nonneg hfp.le _)
    · rw [Real.norm_eq_abs]
      refine (hwV.2 i fun _ => h0).trans ?_
      simp only [Finset.univ_unique, Finset.prod_singleton, Pi.one_apply]
      refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)))
        (Real.rpow_nonneg h0.le _)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le (hmax hw) (by linarith)) hc₀
  have hmv := (convex_closedBall y d).norm_image_sub_le_of_norm_fderiv_le hda hbd
    (Metric.mem_closedBall_self hd0) hp
  rw [hy0, sub_zero, Real.norm_eq_abs, abs_of_pos hfp] at hmv
  have hpd : ‖p - y‖ ≤ d := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hp
  have hKc : (0 : ℝ) ≤ K * c₀ := mul_nonneg hK0.le hc₀
  have hhalf : f p ^ (ρ / 2) ≤ K * c₀ * d := by
    rw [← mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hfp (1 - ρ / 2)), ← Real.rpow_add hfp,
      add_sub_cancel, Real.rpow_one]
    refine hmv.trans ((mul_le_mul_of_nonneg_left hpd (by positivity)).trans (le_of_eq ?_))
    ring
  calc f z ^ ρ ≤ f p ^ ρ := Real.rpow_le_rpow hfz.le hzm hρ.le
    _ = (f p ^ (ρ / 2)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hfp.le]; norm_num
    _ ≤ (K * c₀ * d) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hfp.le _) hhalf 2
    _ = (K * c₀) ^ 2 * d ^ 2 := mul_pow _ _ _

variable (hV : IsOpen V) (hg : ∀ i, IsFlat V (g i)) (hφ : ContDiffOn ℝ ∞ φ V)
  (hmap : MapsTo φ V U)

include hV hg hφ hmap in
/-- **At a zero of one of the `g i` the composition has derivative zero.** -/
theorem hasFDerivAt_flatComp_zero (hkl : ∀ i, k i < l i) (hΦ : HasOrder U 0 k Φ)
    (hm : Decays g V 0 l m) {y : E} (hy : y ∈ V) {j : ι} (hy0 : g j y = 0) :
    HasFDerivAt (flatComp Φ φ g m) (0 : E →L[ℝ] W) y := by
  set ρ : ℝ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ (fun i => l i - k i) / 2 with hρ
  have hρi : ∀ i, 2 * ρ ≤ l i - k i := fun i => by
    rw [hρ, mul_div_cancel₀ _ two_ne_zero]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hρ0 : 0 < ρ := half_pos ((Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (hkl i))
  set b : ℝ := ∑ i, |g i y| + 1
  obtain ⟨C, hC⟩ := hasOrder_zero.1 hΦ (φ y) (hmap hy) b
  obtain ⟨C', hC'⟩ := decays_zero.1 hm y hy ρ hρ0
  obtain ⟨C'', hC''⟩ := (hg j).exists_rpow_le_sq hV hy hy0 hρ0
  have hgt : ∀ᶠ z in 𝓝 y, ∀ i, g i z < |g i y| + 1 := eventually_all.2 fun i =>
    ((hg i).1.continuousOn.continuousAt (hV.mem_nhds hy)).eventually
      (gt_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _)))
  have hφt := (hφ.continuousOn.continuousAt (hV.mem_nhds hy)).eventually hC
  set B : ℝ := ∏ i ∈ Finset.univ.erase j, max 1 (|g i y| + 1) ^ (l i - k i)
  have hO : (fun z => flatComp Φ φ g m z) =O[𝓝 y] fun z => ‖z - y‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (|C'| * |C| * (|C''| * B * max 1 (|g j y| + 1) ^ (l j - k j))) ?_
    filter_upwards [hgt, hφt, hC', hC''] with z h1 h2 h3 h4
    rw [flatComp, norm_pow, norm_norm]
    split_ifs with hpos
    · have hb : ∀ i, g i z ∈ Ioc 0 b := fun i => ⟨hpos i, (h1 i).le.trans (add_le_add_left
        (Finset.single_le_sum (fun a _ => abs_nonneg (g a y)) (Finset.mem_univ i)) 1)⟩
      rw [norm_smul, Real.norm_eq_abs]
      have hP : ∀ (e : ι → ℝ), 0 ≤ ∏ i, g i z ^ e i := fun e =>
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hpos i).le _
      calc |m z| * ‖Φ (φ z, fun i => g i z)‖ ≤
            |C'| * (∏ i, g i z ^ (l i - ρ)) * (|C| * ∏ i, g i z ^ (-k i)) := by
            refine mul_le_mul ((h3 hpos).trans ?_) ((h2 _ hb).trans ?_) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) (hP _)) <;>
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (hP _)
        _ = |C'| * |C| * ∏ i, g i z ^ (l i - k i - ρ) := by
            rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Real.rpow_add (hpos i)]
            ring_nf
        _ ≤ _ := by
            rw [mul_assoc (|C'| * |C|)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : ∀ i, ∀ e, 0 ≤ e → e ≤ l i - k i →
                g i z ^ e ≤ max 1 (|g i y| + 1) ^ (l i - k i) := fun i e he he' =>
              (Real.rpow_le_rpow (hpos i).le ((h1 i).le.trans (le_max_right _ _)) he).trans
                (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he')
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
              show l j - k j - ρ = ρ + (l j - k j - 2 * ρ) by ring, Real.rpow_add (hpos j)]
            refine le_of_le_of_eq (mul_le_mul
              (mul_le_mul ((h4 (hpos j)).trans (mul_le_mul_of_nonneg_right (le_abs_self C'')
                (by positivity)))
                (hle j _ (by linarith [hρi j]) (by linarith)) (Real.rpow_nonneg (hpos j).le _)
                (by positivity))
              (Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hpos i).le _) fun i _ =>
                hle i _ (by linarith [hρi i]) (by linarith))
              (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hpos i).le _) (by positivity)) ?_
            ring
    · rw [norm_zero]
      positivity
  refine HasFDerivAt.of_isLittleO ?_
  have h0 : flatComp Φ φ g m y = 0 := if_neg fun h => (h j).ne' hy0
  have h2 : (fun z : E => ‖z - y‖ ^ 2) =o[𝓝 y] fun z => z - y :=
    (Asymptotics.isLittleO_norm_pow_id one_lt_two).comp_tendsto
      (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 y)))
  simpa [h0] using hO.trans_isLittleO h2

variable [FiniteDimensional ℝ X]

include hV hg hφ hmap in
/-- **Flat composition is smooth.** -/
theorem contDiffOn_flatComp (hU : IsOpen U) :
    ∀ {r : ℕ} {k l : ι → ℝ} {Φ : X × (ι → ℝ) → W} {m : E → ℝ}, (∀ i, k i < l i) →
      HasOrder U r k Φ → ContDiffOn ℝ ∞ Φ (U ×ˢ univ.pi fun _ => Ioi 0) →
        Decays g V r l m → ContDiffOn ℝ ∞ m V → ContDiffOn ℝ r (flatComp Φ φ g m) V := by
  have hO : IsOpen (U ×ˢ univ.pi fun _ : ι => Ioi (0 : ℝ)) :=
    hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hpos : ∀ {Φ : X × (ι → ℝ) → W} {m : E → ℝ},
      ContDiffOn ℝ ∞ Φ (U ×ˢ univ.pi fun _ => Ioi 0) → ContDiffOn ℝ ∞ m V → ∀ {y}, y ∈ V →
      (∀ i, 0 < g i y) → DifferentiableAt ℝ (flatComp Φ φ g m) y ∧ ∀ v,
        fderiv ℝ (flatComp Φ φ g m) y v = fderiv ℝ m y v • Φ (φ y, fun i => g i y) +
          m y • fderiv ℝ Φ (φ y, fun i => g i y)
            (fderiv ℝ φ y v, fun i => fderiv ℝ (g i) y v) := by
    intro Φ m hΦ hm y hy h0
    have hev : flatComp Φ φ g m =ᶠ[𝓝 y] fun z => m z • Φ (φ z, fun i => g i z) := by
      filter_upwards [eventually_all.2 fun i =>
        ((hg i).1.continuousOn.continuousAt (hV.mem_nhds hy)).eventually (lt_mem_nhds (h0 i))]
        with z hz using if_pos hz
    have hm' := ((hm.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hΦ' := ((hΦ.contDiffAt (hO.mem_nhds (show (φ y, fun i => g i y) ∈
      U ×ˢ univ.pi fun _ : ι => Ioi (0 : ℝ) from ⟨hmap hy, fun i _ => h0 i⟩))).differentiableAt
      (by simp)).hasFDerivAt
    have hg' : HasFDerivAt (fun z i => g i z)
        (ContinuousLinearMap.pi fun i => fderiv ℝ (g i) y) y := hasFDerivAt_pi.2 fun i =>
      (((hg i).1.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have h := hm'.smul (hΦ'.comp y
      (((hφ.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.prodMk hg'))
    refine ⟨(h.congr_of_eventuallyEq hev).differentiableAt, fun v => ?_⟩
    rw [hev.fderiv_eq, show fderiv ℝ (fun z => m z • Φ (φ z, fun i => g i z)) y = _ from h.fderiv]
    simp [add_comm]
  intro r
  induction r with
  | zero =>
    intro k l Φ m hkl hΦ hΦs hm hms
    refine contDiffOn_zero.2 fun y hy => ContinuousAt.continuousWithinAt ?_
    by_cases h0 : ∀ i, 0 < g i y
    · exact (hpos hΦs hms hy h0).1.continuousAt
    · obtain ⟨j, hj⟩ := not_forall.1 h0
      exact (hasFDerivAt_flatComp_zero hV hg hφ hmap hkl hΦ hm hy
        (le_antisymm (not_lt.1 hj) ((hg j).2.1 y hy))).continuousAt
  | succ r ih =>
    intro k l Φ m hkl hΦ hΦs hm hms
    obtain ⟨hΦ0, hΦu, hΦt⟩ := hasOrder_succ.1 hΦ
    have hzero : ∀ {y}, y ∈ V → ¬(∀ i, 0 < g i y) →
        HasFDerivAt (flatComp Φ φ g m) (0 : E →L[ℝ] W) y := fun {y} hy h0 => by
      obtain ⟨j, hj⟩ := not_forall.1 h0
      exact hasFDerivAt_flatComp_zero hV hg hφ hmap hkl hΦ0 hm.zero hy
        (le_antisymm (not_lt.1 hj) ((hg j).2.1 y hy))
    have hdiff : DifferentiableOn ℝ (flatComp Φ φ g m) V := fun y hy => by
      by_cases h0 : ∀ i, 0 < g i y
      · exact (hpos hΦs hms hy h0).1.differentiableWithinAt
      · exact (hzero hy h0).differentiableAt.differentiableWithinAt
    rw [show ((r + 1 : ℕ) : ℕ∞ω) = (r : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_apply hV.uniqueDiffOn]
    refine ⟨hdiff, fun h => absurd h WithTop.coe_ne_top, fun v => ?_⟩
    set b := finBasis ℝ X
    have hd : ∀ {a : E → ℝ}, ContDiffOn ℝ ∞ a V → ContDiffOn ℝ ∞ (fun z => fderiv ℝ a z v) V :=
      fun ha => (ha.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const
    have hdΦ : ∀ u : X × (ι → ℝ), ContDiffOn ℝ ∞ (fun p => fderiv ℝ Φ p u)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun u =>
      (hΦs.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    set q : Fin (finrank ℝ X) → E → ℝ := fun i z => b.repr (fderiv ℝ φ z v) i
    have hq : ∀ i, ContDiffOn ℝ ∞ (q i) V := fun i =>
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp_contDiffOn
        ((hφ.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const)
    have hgc : ∀ i, ContinuousOn (g i) V := fun i => (hg i).1.continuousOn
    have h1 := ih hkl hΦ.of_succ hΦs ((decays_succ.1 hm).2 v) (hd hms)
    have h2 : ∀ j, ContDiffOn ℝ r (flatComp (fun p => fderiv ℝ Φ p (0, Pi.single j 1)) φ g
        (m * fun z => fderiv ℝ (g j) z v)) V := fun j =>
      ih (k := k + Pi.single j 1) (l := l + Pi.single j 1)
        (fun i => by simpa using hkl i) (hΦt j) (hdΦ _)
        (hm.of_succ.mul hV hms (hd (hg j).1)
          (Decays.single hV hgc j ((decays_succ.1 ((hg j).2.2 (r + 1))).2 v)))
        (hms.mul (hd (hg j).1))
    have h3 : ∀ i, ContDiffOn ℝ r (flatComp (fun p => fderiv ℝ Φ p (b i, 0)) φ g (m * q i)) V :=
      fun i => ih (l := l + 0) (fun a => by simpa using hkl a) (hΦu _) (hdΦ _)
        (hm.of_succ.mul hV hms (hq i) (decays_of_contDiffOn hV hgc (hq i)))
        (hms.mul (hq i))
    refine ((h1.add (ContDiffOn.sum (s := Finset.univ) fun j _ => h2 j)).add
      (ContDiffOn.sum (s := Finset.univ) fun i _ => h3 i)).congr fun y hy => ?_
    rw [fderivWithin_of_isOpen hV hy]
    simp only [flatComp]
    by_cases h0 : ∀ i, 0 < g i y
    · rw [(hpos hΦs hms hy h0).2 v]
      simp only [h0, implies_true, if_true, Pi.mul_apply, mul_smul, q, ← Finset.smul_sum,
        add_assoc]
      congr 1
      rw [← smul_add]
      congr 1
      have hdec : (fderiv ℝ φ y v, fun i => fderiv ℝ (g i) y v) =
          (∑ j, fderiv ℝ (g j) y v • ((0 : X), (Pi.single j 1 : ι → ℝ))) +
            ∑ i, b.repr (fderiv ℝ φ y v) i • (b i, (0 : ι → ℝ)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, b.sum_repr]
        · funext a
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hdec, map_add, map_sum, map_sum]
      simp only [map_smul]
    · rw [(hzero hy h0).fderiv]
      simp [h0]

end QuantisationTheory.BVBFV.SeamRegularisation
