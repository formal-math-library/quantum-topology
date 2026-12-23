/-
Arcs of a regular level of a height on a periodic strip, and coordinates along them.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.LevelArcs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinates along level arcs of a strip

A height `g` on the strip `-1 ≤ x ≤ 1` of period one in `θ` is regular at a level `t` when its
differential vanishes at no point of the level and its restrictions to the edges are regular
there. Such a level crosses the edges only at starts of arcs, which are embedded with non-zero
velocity up to their ends, and each arc has coordinates `(y, τ)`: the height is `t + τ`, the ends
are `y = ±1` and stay on their edges.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsRegularLevel`
* `Manifold3.SeifertIsotopy.Thin.IsBandArc`
* `Manifold3.SeifertIsotopy.Thin.IsArcChart`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isBandArc`
* `Manifold3.SeifertIsotopy.Thin.exists_isArcChart`
-/

open Set Function Filter Topology Metric LipschitzFlow SmoothFlow
open scoped Real NNReal ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A level at which a periodic height on the strip is regular, also along the edges. -/
structure IsRegularLevel (g : ℝ × ℝ → ℝ) (t : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  period : ∀ z, g (z + (0, 1)) = g z
  regular : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → g z = t → fderiv ℝ g z ≠ 0
  edge : ∀ z : ℝ × ℝ, |z.1| = 1 → g z = t → fderiv ℝ g z (0, 1) ≠ 0

/-- An arc of a level across the strip, parametrised on `[-1, 1]`, meeting no translate of
itself. -/
structure IsBandArc (g : ℝ × ℝ → ℝ) (t : ℝ) (w : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  level : ∀ y ∈ Icc (-1 : ℝ) 1, g (w y) = t
  velocity : ∀ y ∈ Icc (-1 : ℝ) 1, deriv w y ≠ 0
  start : |(w (-1)).1| = 1
  finish : |(w 1).1| = 1
  inside : ∀ y ∈ Ioo (-1 : ℝ) 1, |(w y).1| < 1
  injOn : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
    w y = w r + (0, (k : ℝ)) → y = r ∧ k = 0

/-- Coordinates `(y, τ)` along an arc, with `t + τ` the height. -/
structure IsArcChart (g : ℝ × ℝ → ℝ) (t : ℝ) (C : ℝ × ℝ → ℝ × ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  smooth : ContDiff ℝ ∞ C
  height : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ τ, |τ| ≤ δ → g (C (y, τ)) = t + τ
  start : |(C (-1, 0)).1| = 1
  finish : |(C (1, 0)).1| = 1
  fst_end : ∀ y τ : ℝ, y = -1 ∨ y = 1 → (C (y, τ)).1 = (C (y, 0)).1
  inside : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ τ, |(C (y, τ)).1| < 1
  immersed : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ τ, |τ| ≤ δ → Injective (fderiv ℝ C (y, τ))
  injOn : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ τ σ, |τ| ≤ δ → |σ| ≤ δ → ∀ k : ℤ,
    C (y, τ) = C (r, σ) + (0, (k : ℝ)) → y = r ∧ τ = σ ∧ k = 0

variable {g : ℝ × ℝ → ℝ} {t : ℝ}

/-- The differential of a function of the plane on a vector. -/
theorem fderiv_apply_prod (f : ℝ × ℝ → ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ f z v = v.1 * fderiv ℝ f z (1, 0) + v.2 * fderiv ℝ f z (0, 1) := by
  conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The strip doubled along its edges. -/
def doubled (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  g (Real.cos z.1, z.2)

/-- The differential of the doubled height. -/
theorem fderiv_doubled (hg : ContDiff ℝ ∞ g) (z v : ℝ × ℝ) :
    fderiv ℝ (doubled g) z v = -Real.sin z.1 * v.1 * fderiv ℝ g (Real.cos z.1, z.2) (1, 0) +
      v.2 * fderiv ℝ g (Real.cos z.1, z.2) (0, 1) := by
  have h := (hg.differentiable (by simp) (Real.cos z.1, z.2)).hasFDerivAt.comp z
    ((((Real.hasDerivAt_cos z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))))
  rw [show fderiv ℝ (doubled g) z = _ from h.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_prod g (Real.cos z.1, z.2)]
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- The doubled height is a doubled strip. -/
theorem IsRegularLevel.isDoubledStrip (h : IsRegularLevel g t) : IsDoubledStrip (doubled g) where
  smooth := h.smooth.comp ((Real.contDiff_cos.comp contDiff_fst).prodMk contDiff_snd)
  period_fst z := by simp [doubled]
  period_snd z := by simpa [doubled] using h.period (Real.cos z.1, z.2)
  edge z hz := by
    rw [fderiv_doubled h.smooth]
    rcases hz with hz | hz <;> simp [hz]

/-- A regular level of a strip is a regular level of its double. -/
theorem IsRegularLevel.fderiv_doubled_ne_zero (h : IsRegularLevel g t) {z : ℝ × ℝ}
    (hz : doubled g z = t) : fderiv ℝ (doubled g) z ≠ 0 := by
  intro h0
  have h1 := fderiv_doubled h.smooth z (1, 0)
  have h2 := fderiv_doubled h.smooth z (0, 1)
  simp only [h0, zero_apply, mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add] at h1 h2
  by_cases hs : Real.sin z.1 = 0
  · refine h.edge _ ?_ hz h2.symm
    show |Real.cos z.1| = 1
    rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, one_pow]
    linarith [Real.sin_sq_add_cos_sq z.1, show Real.sin z.1 ^ 2 = 0 by rw [hs]; norm_num]
  · refine h.regular (Real.cos z.1, z.2) (Real.abs_cos_le_one _) hz (ContinuousLinearMap.ext fun v => ?_)
    rw [fderiv_apply_prod g (Real.cos z.1, z.2) v, ← h2,
      (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 hs)]
    simp

/-- **An arc starts at every crossing of an edge.** -/
theorem exists_isBandArc (hg : IsRegularLevel g t) {p : ℝ × ℝ} (hp : |p.1| = 1) (hpt : g p = t) :
    ∃ w, IsBandArc g t w ∧ w (-1) = p := by
  set G := doubled g
  have hG : IsDoubledStrip G := hg.isDoubledStrip
  obtain ⟨u₀, hu₀, hu₀'⟩ : ∃ u₀ : ℝ, (u₀ = 0 ∨ u₀ = π) ∧ Real.cos u₀ = p.1 := by
    rcases (abs_eq zero_le_one).1 hp with h | h
    · exact ⟨0, Or.inl rfl, by rw [h, Real.cos_zero]⟩
    · exact ⟨π, Or.inr rfl, by rw [h, Real.cos_pi]⟩
  have hGp : G (u₀, p.2) = t := by simp [G, doubled, hu₀', hpt]
  have hp' : fderiv ℝ G (u₀, p.2) (0, 1) ≠ 0 := by
    rw [fderiv_doubled hg.smooth]
    simpa [hu₀'] using hg.edge p hp hpt
  obtain ⟨z, T, hz, hz0⟩ := exists_isLevelArc hG (p := (u₀, p.2)) hu₀ hp'
    fun q hq => hg.fderiv_doubled_ne_zero (hq.trans hGp)
  obtain ⟨σ, hσ, hsol⟩ := hz.sol
  set β : ℝ → ℝ × ℝ := fun s => (Real.cos (z s).1, (z s).2)
  have hβc : Continuous β := (Real.continuous_cos.comp hsol.continuous.fst).prodMk hsol.continuous.snd
  -- the gradient of the strip cut off far from the arc
  obtain ⟨R, hR0, hR⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hβc).isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump ((0 : ℝ), (0 : ℝ)) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set V : ℝ × ℝ → ℝ × ℝ := fun y => b y • rotGrad g y
  have hV : ContDiff ℝ ∞ V := by
    have h := hg.smooth.fderiv_right (m := ∞) (by simp)
    exact b.contDiff.smul ((h.clm_apply contDiff_const).neg.prodMk (h.clm_apply contDiff_const))
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -, -⟩ := exists_contDiff_flow hV b.hasCompactSupport.smul_right
  have hb : ∀ s ∈ Icc 0 T, b (β s) = 1 := fun s hs => b.one_of_mem_closedBall
    (closedBall_subset_closedBall (by linarith) (hR (mem_image_of_mem β hs)))
  -- the change of time
  have hc : Continuous fun s => -σ * Real.sin (z s).1 :=
    continuous_const.mul (Real.continuous_sin.comp hsol.continuous.fst)
  set τ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, -σ * Real.sin (z r).1
  have hτ : ∀ s, HasDerivAt τ (-σ * Real.sin (z s).1) s := fun s =>
    (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun s => (hτ s).continuousAt
  have hβd : ∀ s, HasDerivAt β ((-σ * Real.sin (z s).1) • rotGrad g (β s)) s := by
    intro s
    have h := hsol s
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    refine (((Real.hasDerivAt_cos _).comp s h1).prodMk h2).congr_deriv ?_
    simp only [rotGrad, Prod.smul_mk, smul_eq_mul, fderiv_doubled hg.smooth, G, β,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', comp_apply, Prod.mk.injEq]
    constructor <;> ring
  obtain ⟨K, _, hK, -⟩ := exists_lipschitzWith_bound (hV.of_le (by simp))
    b.hasCompactSupport.smul_right
  have hβΘ : ∀ s ∈ Icc 0 T, β s = Θ (τ s) p := by
    intro s hs
    have h := dist_le_of_trajectories_ODE (v := fun s y => (-σ * Real.sin (z s).1) • V y)
      (K := K) (δ := 0) (f := β) (g := fun s => Θ (τ s) p) (a := 0) (b := T) (fun r => ?_)
      hβc.continuousOn (fun r hr => ?_) ?_ (fun r _ => ?_) ?_ s hs
    · simpa using h
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_smul₀]
      refine (mul_le_of_le_one_left dist_nonneg ?_).trans (hK.dist_le_mul x y)
      rw [norm_mul, norm_neg]
      rcases hσ with rfl | rfl <;> simp [Real.abs_sin_le_one]
    · refine ((hβd r).congr_deriv ?_).hasDerivWithinAt
      simp only [V, hb r (Ico_subset_Icc_self hr), one_smul]
    · exact ((hΘ.continuous.comp (hτc.prodMk continuous_const))).continuousOn
    · exact ((hΘd (τ r) p).scomp r (hτ r)).hasDerivWithinAt
    · simp [hτ0, hΘ0, β, hz0, hu₀']
  have hsign : ∀ s ∈ Ioo 0 T, 0 < Real.sin (z s).1 := fun s hs =>
    Real.sin_pos_of_mem_Ioo (hz.inside s hs)
  have hmono : StrictMonoOn (fun s => -σ * τ s) (Icc 0 T) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) (continuous_const.mul hτc).continuousOn
      (f' := fun s => -σ * (-σ * Real.sin (z s).1))
      (fun s _ => ((hτ s).const_mul (-σ)).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rcases hσ with rfl | rfl <;> simpa using hsign s hs
  set T' := τ T
  have hT' : 0 < -σ * T' := by
    have := hmono (left_mem_Icc.2 hz.pos.le) (right_mem_Icc.2 hz.pos.le) hz.pos
    simpa [hτ0] using this
  have hT'0 : T' ≠ 0 := fun h => by simp [h] at hT'
  -- every time between comes from the arc
  have hpre : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc 0 T, τ s = (y + 1) / 2 * T' ∧
      (y ∈ Ioo (-1 : ℝ) 1 → s ∈ Ioo 0 T) := by
    intro y hy
    obtain ⟨s, hs, hse⟩ : -σ * ((y + 1) / 2 * T') ∈ (fun s => -σ * τ s) '' Icc 0 T := by
      refine intermediate_value_Icc hz.pos.le (f := fun s => -σ * τ s)
        (continuous_const.mul hτc).continuousOn ⟨?_, ?_⟩
      · show -σ * τ 0 ≤ _
        rw [hτ0, mul_zero, mul_left_comm]
        exact mul_nonneg (by linarith [hy.1]) hT'.le
      · show _ ≤ -σ * τ T
        rw [mul_left_comm]
        exact mul_le_of_le_one_left hT'.le (by linarith [hy.2])
    have hse' : τ s = (y + 1) / 2 * T' :=
      mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) hse
    refine ⟨s, hs, hse', fun hy' => ⟨hs.1.lt_of_ne fun h => ?_, hs.2.lt_of_ne fun h => ?_⟩⟩
    · rw [← h, hτ0] at hse'
      have := (mul_eq_zero.1 hse'.symm).resolve_right hT'0
      linarith [hy'.1]
    · rw [h] at hse'
      have : (y + 1) / 2 = 1 := mul_right_cancel₀ hT'0 (by rw [one_mul]; exact hse'.symm)
      linarith [hy'.2]
  refine ⟨fun y => Θ ((y + 1) / 2 * T') p, ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_,
    fun y hy => ?_, fun y hy r hr k h => ?_⟩, by simp [hΘ0]⟩
  · exact hΘ.comp ((((contDiff_id.add contDiff_const).div_const 2).mul contDiff_const).prodMk
      contDiff_const)
  · obtain ⟨s, hs, he, -⟩ := hpre y hy
    show g (Θ _ p) = t
    rw [← he, ← hβΘ s hs]
    exact (hz.level s).trans hGp
  · obtain ⟨s, hs, he, -⟩ := hpre y hy
    have hd : HasDerivAt (fun y : ℝ => (y + 1) / 2 * T') (1 / 2 * T') y :=
      (((hasDerivAt_id y).add_const 1).div_const 2).mul_const T'
    rw [show deriv (fun y => Θ ((y + 1) / 2 * T') p) y = _ from ((hΘd _ p).scomp y hd).deriv, ← he,
      ← hβΘ s hs]
    simp only [V, hb s hs, one_smul]
    refine smul_ne_zero (mul_ne_zero (by norm_num) hT'0) fun h0 => ?_
    refine hg.regular (β s) (Real.abs_cos_le_one _) ((hz.level s).trans hGp) (ContinuousLinearMap.ext fun v => ?_)
    simp only [rotGrad, Prod.mk_eq_zero, neg_eq_zero] at h0
    rw [fderiv_apply_prod, h0.1, h0.2]
    simp
  · simpa [hΘ0] using hp
  · have h := hβΘ T (right_mem_Icc.2 hz.pos.le)
    show |(Θ _ p).1| = 1
    rw [show ((1 : ℝ) + 1) / 2 * T' = T' by ring, ← h]
    rcases hz.finish with he | he <;> simp [β, he]
  · obtain ⟨s, hs, he, hin⟩ := hpre y (Ioo_subset_Icc_self hy)
    show |(Θ _ p).1| < 1
    rw [← he, ← hβΘ s hs, abs_lt]
    have hu := hz.inside s (hin hy)
    constructor
    · rw [show (-1 : ℝ) = Real.cos π by simp]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hu.1.le le_rfl hu.2
    · rw [show (1 : ℝ) = Real.cos 0 by simp]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.2.le hu.1
  · obtain ⟨s, hs, he, -⟩ := hpre y hy
    obtain ⟨s', hs', he', -⟩ := hpre r hr
    simp only [← he, ← he', ← hβΘ s hs, ← hβΘ s' hs'] at h
    simp only [β, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at h
    have hrange : ∀ s ∈ Icc 0 T, (z s).1 ∈ Icc 0 π := by
      intro s hs
      rcases hs.1.eq_or_lt with rfl | h1
      · rcases hz.start with h' | h' <;> simp [h', Real.pi_pos.le]
      rcases hs.2.eq_or_lt with rfl | h2
      · rcases hz.finish with h' | h' <;> simp [h', Real.pi_pos.le]
      · exact Ioo_subset_Icc_self (hz.inside s ⟨h1, h2⟩)
    have hu := Real.injOn_cos (hrange s hs) (hrange s' hs') h.1
    have hzz : z s = z s' + (0, (k : ℝ)) := Prod.ext (by simpa using hu) (by simpa using h.2)
    by_cases hk : k = 0
    · refine ⟨?_, hk⟩
      rw [hk, Int.cast_zero, Prod.mk_zero_zero, add_zero] at hzz
      rw [hz.injOn hs hs' hzz, he'] at he
      linarith [mul_right_cancel₀ hT'0 he]
    · exact absurd hzz (hz.disjoint k hk s hs s' hs')

/-- The gradient, stretched to be tangent to the edges, and scaled to raise the height at unit
speed where the squared length `den` is above `κ`. -/
def raisingField (g : ℝ × ℝ → ℝ) (κ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let den := (1 - z.1 ^ 2) * fderiv ℝ g z (1, 0) ^ 2 + fderiv ℝ g z (0, 1) ^ 2
  (Real.smoothTransition (2 * den / κ - 1) / den) •
    (((1 - z.1 ^ 2) * fderiv ℝ g z (1, 0), fderiv ℝ g z (0, 1)) : ℝ × ℝ)

/-- The raising field is smooth. -/
theorem contDiff_raisingField (hg : ContDiff ℝ ∞ g) {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ ∞ (raisingField g κ) := by
  have h := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ g z (1, 0) := h.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ fun z => fderiv ℝ g z (0, 1) := h.clm_apply contDiff_const
  have hω : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.1 ^ 2 := contDiff_const.sub (contDiff_fst.pow 2)
  set den : ℝ × ℝ → ℝ := fun z => (1 - z.1 ^ 2) * fderiv ℝ g z (1, 0) ^ 2 + fderiv ℝ g z (0, 1) ^ 2
  have hden : ContDiff ℝ ∞ den := (hω.mul (h1.pow 2)).add (h2.pow 2)
  have hscal : ContDiff ℝ ∞ fun z => Real.smoothTransition (2 * den z / κ - 1) / den z := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases lt_or_ge (den z) (κ / 2) with hz | hz
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hden.continuous.continuousAt.eventually (gt_mem_nhds hz)] with y hy
      rw [Real.smoothTransition.zero_of_nonpos, zero_div]
      rw [sub_nonpos, div_le_one hκ]
      linarith
    · exact ((Real.smoothTransition.contDiff.comp (((contDiff_const.mul hden).div_const κ).sub
        contDiff_const)).contDiffAt).div hden.contDiffAt (by linarith)
  exact hscal.smul ((hω.mul h1).prodMk h2)

/-- **An arc has coordinates.** -/
theorem exists_isArcChart (hg : IsRegularLevel g t) {w : ℝ → ℝ × ℝ} (hw : IsBandArc g t w) :
    ∃ C δ, IsArcChart g t C δ ∧ ∀ y, C (y, 0) = w y := by
  set den : ℝ × ℝ → ℝ := fun z => (1 - z.1 ^ 2) * fderiv ℝ g z (1, 0) ^ 2 + fderiv ℝ g z (0, 1) ^ 2
  have hdenc : Continuous den := by
    have h := hg.smooth.continuous_fderiv (by simp)
    exact ((continuous_const.sub (continuous_fst.pow 2)).mul
      ((h.clm_apply continuous_const).pow 2)).add ((h.clm_apply continuous_const).pow 2)
  have hpos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < den (w y) := by
    intro y hy
    rcases eq_or_ne (fderiv ℝ g (w y) (0, 1)) 0 with h0 | h0
    · have hlt : |(w y).1| < 1 := by
        rcases hy.1.eq_or_lt with rfl | h1
        · exact absurd h0 (hg.edge _ hw.start (hw.level _ (by simp)))
        rcases hy.2.eq_or_lt with rfl | h2
        · exact absurd h0 (hg.edge _ hw.finish (hw.level _ (by simp)))
        · exact hw.inside y ⟨h1, h2⟩
      have h1 : fderiv ℝ g (w y) (1, 0) ≠ 0 := fun h1 =>
        hg.regular (w y) hlt.le (hw.level y hy) (ContinuousLinearMap.ext fun v => by
          rw [fderiv_apply_prod, h0, h1]; simp)
      have hω : 0 < 1 - (w y).1 ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hlt)
      simp only [den, h0]
      positivity
    · have hω : 0 ≤ 1 - (w y).1 ^ 2 := by
        refine sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 ?_)
        rcases hy.1.eq_or_lt with rfl | h1
        · exact hw.start.le
        rcases hy.2.eq_or_lt with rfl | h2
        · exact hw.finish.le
        · exact (hw.inside y ⟨h1, h2⟩).le
      simp only [den]
      positivity
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (hdenc.comp hw.smooth.continuous).continuousOn
  set κ := den (w y₀) / 2
  have hκ : 0 < κ := half_pos (hpos y₀ hy₀)
  obtain ⟨R, hR0, hR⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
    hw.smooth.continuous).isBounded.subset_ball_lt 0 0
  let b : ContDiffBump ((0 : ℝ), (0 : ℝ)) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set N : ℝ × ℝ → ℝ × ℝ := fun z => b z • raisingField g κ z
  have hN : ContDiff ℝ ∞ N := b.contDiff.smul (contDiff_raisingField hg.smooth hκ)
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, -⟩ := exists_contDiff_flow hN b.hasCompactSupport.smul_right
  set C : ℝ × ℝ → ℝ × ℝ := fun q => Θ q.2 (w q.1)
  have hC : ContDiff ℝ ∞ C := hΘ.comp (contDiff_snd.prodMk (hw.smooth.comp contDiff_fst))
  have hC0 : ∀ y, C (y, 0) = w y := fun y => hΘ0 _
  have hCd : ∀ y τ, HasDerivAt (fun σ => C (y, σ)) (N (C (y, τ))) τ := fun y τ => hΘd τ (w y)
  -- the field raises at unit speed near the arc
  set W : Set (ℝ × ℝ) := {z | κ < den z} ∩ ball ((0 : ℝ), (0 : ℝ)) (R + 1)
  have hWo : IsOpen W := (isOpen_lt continuous_const hdenc).inter isOpen_ball
  have hdgN : ∀ z ∈ W, fderiv ℝ g z (N z) = 1 := by
    intro z hz
    have hden0 : den z ≠ 0 := (hκ.trans hz.1).ne'
    have h1 : Real.smoothTransition (2 * den z / κ - 1) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_sub_iff_add_le, le_div_iff₀ hκ]
      linarith [show κ < den z from hz.1]
    simp only [N, b.one_of_mem_closedBall (ball_subset_closedBall hz.2), one_smul, raisingField]
    rw [show (1 - z.1 ^ 2) * fderiv ℝ g z (1, 0) ^ 2 + fderiv ℝ g z (0, 1) ^ 2 = den z from rfl, h1,
      map_smul, fderiv_apply_prod, smul_eq_mul]
    field_simp
    simp only [den]
  have hwW : ∀ y ∈ Icc (-1 : ℝ) 1, w y ∈ W := fun y hy =>
    ⟨(half_lt_self (hpos y₀ hy₀)).trans_le (hmin hy),
      ball_subset_ball (by linarith) (hR (mem_image_of_mem w hy))⟩
  -- the edges are invariant
  have hline : ∀ e θ : ℝ, e ^ 2 = 1 → ∀ τ, (Θ τ (e, θ)).1 = e := by
    intro e θ he τ
    set f : ℝ → ℝ := fun r => (N (e, r)).2
    have hNe : ∀ r, N (e, r) = ((0 : ℝ), f r) := fun r => by
      simp [f, N, raisingField, he]
    obtain ⟨K, C', hK, hC'⟩ := exists_lipschitzWith_bound (hN.of_le (by simp))
      b.hasCompactSupport.smul_right
    have hKf : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun r s => by
      refine le_trans ?_ ((hK.dist_le_mul (e, r) (e, s)).trans_eq (by simp [Prod.dist_eq]))
      simp only [hNe, Prod.dist_eq]
      exact le_max_right _ _
    have hCf : ∀ r, ‖f r‖ ≤ C' := fun r => (_root_.norm_snd_le _).trans (hC' (e, r))
    obtain ⟨φ, hφ0, hφ⟩ := exists_flow hKf hCf
    have hsol : IsSol (fun _ => N) fun s => ((e, φ s θ) : ℝ × ℝ) := fun s =>
      ((hasDerivAt_const s e).prodMk (hφ θ s)).congr_deriv (hNe _).symm
    have := congrFun (IsSol.eq_of_eq (fun _ => hK) (fun s => hΘd s (e, θ)) hsol
      (s := 0) (by simp [hΘ0, hφ0])) τ
    rw [this]
  have hend : ∀ y τ, y = -1 ∨ y = 1 → (C (y, τ)).1 = (C (y, 0)).1 := by
    intro y τ hy
    have h2 : (w y).1 ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 (by
      rcases hy with rfl | rfl
      exacts [hw.start, hw.finish]))
    rw [hC0]
    exact hline _ (w y).2 h2 τ
  have hinside : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ τ, |(C (y, τ)).1| < 1 := by
    intro y hy τ
    have hne : ∀ σ, (C (y, σ)).1 ^ 2 ≠ 1 := fun σ h => by
      have := hline _ (C (y, σ)).2 h (-σ)
      rw [Prod.mk.eta, ← hΘadd, neg_add_cancel, hΘ0] at this
      have h1 := hw.inside y hy
      rw [this, ← sq_lt_one_iff_abs_lt_one, h] at h1
      exact lt_irrefl _ h1
    rw [← sq_lt_one_iff_abs_lt_one]
    by_contra hge
    have h0 : (C (y, 0)).1 ^ 2 < 1 := by
      rw [hC0, sq_lt_one_iff_abs_lt_one]
      exact hw.inside y hy
    obtain ⟨σ, -, hσ⟩ := intermediate_value_uIcc (a := 0) (b := τ)
      (f := fun σ => (C (y, σ)).1 ^ 2) ((hC.continuous.comp (continuous_const.prodMk
        continuous_id)).fst.pow 2).continuousOn
      (mem_uIcc.2 (Or.inl ⟨h0.le, not_lt.1 hge⟩) : (1 : ℝ) ∈ uIcc _ _)
    exact hne σ hσ
  -- immersed and injective along the arc
  have himm0 : ∀ y ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ C (y, 0)) := by
    intro y hy
    have hd := (hC.differentiable (by simp) (y, 0)).hasFDerivAt
    have h1 : fderiv ℝ C (y, 0) (1, 0) = deriv w y := by
      have h := hd.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ)))
      rw [show (C ∘ fun r : ℝ => (id r, (0 : ℝ))) = w from funext hC0] at h
      exact h.deriv.symm
    have h2 : fderiv ℝ C (y, 0) (0, 1) = N (w y) := by
      have h := hd.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id 0))
      exact ((hCd y 0).unique h).symm.trans (by rw [hC0])
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : v.1 • deriv w y + v.2 • N (w y) = 0 := by
      rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_add]
      simpa using hv
    have hgw : fderiv ℝ g (w y) (deriv w y) = 0 := by
      have hcomp := (hg.smooth.differentiable (by simp) (w y)).hasFDerivAt.comp_hasDerivAt y
        (hw.smooth.differentiable (by simp) y).hasDerivAt
      have hz := ((hasDerivAt_const y t).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)).congr
        (fun r hr => hw.level r hr) (hw.level y hy)
      exact ((uniqueDiffOn_Icc (by norm_num)) y hy).eq_deriv _ hcomp.hasDerivWithinAt hz
    have h3 := congrArg (fderiv ℝ g (w y)) hv'
    rw [map_add, map_smul, map_smul, hgw, hdgN _ (hwW y hy), map_zero, smul_zero, zero_add,
      smul_eq_mul, mul_one] at h3
    rw [h3, zero_smul, add_zero] at hv'
    exact Prod.ext ((smul_eq_zero.1 hv').resolve_right (hw.velocity y hy)) h3
  have hloc : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ Ω, IsOpen Ω ∧ (y, (0 : ℝ)) ∈ Ω ∧ InjOn C Ω ∧
      ∀ q ∈ Ω, Injective (fderiv ℝ C q) := by
    intro y hy
    set L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ C (y, 0)).toLinearMap
      (himm0 y hy)).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt C (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (y, 0) := by
      rw [show (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ C (y, 0) from ContinuousLinearMap.ext fun _ => rfl]
      exact hC.contDiffAt.hasStrictFDerivAt (by simp)
    have hopen : ∀ᶠ q in 𝓝 (y, (0 : ℝ)), Injective (fderiv ℝ C q) := by
      have := (hC.continuous_fderiv (by simp)).continuousAt (x := (y, (0 : ℝ))) |>.eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds (himm0 y hy))
      exact this
    obtain ⟨Ω, hΩ, hΩo, hyΩ⟩ := _root_.eventually_nhds_iff.1 (hopen.and (eventually_of_mem
      ((hstrict.toOpenPartialHomeomorph C).open_source.mem_nhds
        hstrict.mem_toOpenPartialHomeomorph_source) fun q hq => hq))
    refine ⟨Ω, hΩo, hyΩ, fun a ha b hb hab => ?_, fun q hq => (hΩ q hq).1⟩
    exact (hstrict.toOpenPartialHomeomorph C).injOn (hΩ a ha).2 (hΩ b hb).2
      (by rw [hstrict.toOpenPartialHomeomorph_coe]; exact hab)
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-1 : ℝ) 1,
      C (y, τ) ∈ W ∧ Injective (fderiv ℝ C (y, τ)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨Ω, hΩo, hyΩ, -, hΩ⟩ := hloc y hy
    have hsw : Continuous fun p : ℝ × ℝ => (p.2, p.1) := continuous_swap
    filter_upwards [(hC.continuous.comp hsw).continuousAt (x := (0, y)) |>.eventually
      (hWo.mem_nhds (by simpa [hC0] using hwW y hy)), hsw.continuousAt.eventually
      (hΩo.mem_nhds hyΩ)] with p hp hp'
    exact ⟨hp, hΩ _ hp'⟩
  set k₀ : ℤ := ⌈2 * (R + 1)⌉
  have hsep : ∀ k ∈ Finset.Icc (-k₀) k₀, ∀ᶠ τ in 𝓝 (0 : ℝ),
      ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        C (q.1, τ) = C (q.2, τ) + (0, (k : ℝ)) → q.1 = q.2 ∧ k = 0 := by
    intro k _
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨y, r⟩ ⟨hy, hr⟩
    have c₁ : Continuous fun p : ℝ × ℝ × ℝ => C (p.2.1, p.1) :=
      hC.continuous.comp (continuous_snd.fst.prodMk continuous_fst)
    have c₂ : Continuous fun p : ℝ × ℝ × ℝ => C (p.2.2, p.1) + ((0 : ℝ), (k : ℝ)) :=
      (hC.continuous.comp (continuous_snd.snd.prodMk continuous_fst)).add continuous_const
    by_cases he : w y = w r + (0, (k : ℝ))
    · obtain ⟨rfl, rfl⟩ := hw.injOn y hy r hr k he
      obtain ⟨Ω, hΩo, hyΩ, hΩi, -⟩ := hloc y hy
      filter_upwards [((continuous_snd.fst.prodMk continuous_fst).continuousAt
        (x := ((0 : ℝ), y, y))).eventually (hΩo.mem_nhds hyΩ),
        ((continuous_snd.snd.prodMk continuous_fst).continuousAt
        (x := ((0 : ℝ), y, y))).eventually (hΩo.mem_nhds hyΩ)] with p hp hp' hpe
      simp only [Int.cast_zero, Prod.mk_zero_zero, add_zero] at hpe
      exact ⟨(Prod.mk.inj (hΩi hp hp' hpe)).1, rfl⟩
    · filter_upwards [(c₁.prodMk c₂).continuousAt.eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (C (y, 0), C (r, 0) + ((0 : ℝ), (k : ℝ))) ∈ (diagonal (ℝ × ℝ))ᶜ by
          simpa [hC0] using he))] with p hp hpe
      exact absurd hpe hp
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1
    (hev.and ((eventually_all_finset _).2 hsep))
  have hd' : ∀ τ : ℝ, |τ| ≤ η / 2 → dist τ 0 < η := fun τ hτ => by
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith
  have hheight : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ η / 2 → g (C (y, τ)) = t + τ := by
    intro y hy τ hτ
    have hd : ∀ σ ∈ Icc (-(η / 2)) (η / 2),
        HasDerivWithinAt (fun σ => g (C (y, σ)) - σ) 0 (Icc (-(η / 2)) (η / 2)) σ := by
      intro σ hσ
      have h := ((hg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt σ
        (hCd y σ)).sub (hasDerivAt_id σ)
      rw [hdgN _ ((hηP (hd' σ (abs_le.2 hσ))).1 y hy).1, sub_self] at h
      exact h.hasDerivWithinAt
    have := (convex_Icc (-(η / 2)) (η / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hd (fun σ _ => by simp) (show (0 : ℝ) ∈ _ by simp; positivity) (abs_le.1 hτ)
    simp only [zero_mul, norm_le_zero_iff, hC0, hw.level y hy, sub_zero, sub_eq_zero] at this
    linarith
  refine ⟨C, η / 2, ⟨half_pos hη, hC, fun y hy τ hτ => ?_, by rw [hC0]; exact hw.start,
    by rw [hC0]; exact hw.finish, hend, hinside, fun y hy τ hτ => ?_, ?_⟩, hC0⟩
  · exact hheight y hy τ hτ
  · exact ((hηP (hd' τ hτ)).1 y hy).2
  · intro y hy r hr τ σ hτ hσ k h
    have hper : ∀ z, g (z + (0, (k : ℝ))) = g z := fun z => by
      have : Periodic g ((0, 1) : ℝ × ℝ) := hg.period
      simpa using this.zsmul k z
    have hτσ : τ = σ := by
      have := congrArg g h
      rw [hper, hheight y hy τ hτ, hheight r hr σ hσ] at this
      linarith
    subst hτσ
    have hk : k ∈ Finset.Icc (-k₀) k₀ := by
      have hb : ∀ y ∈ Icc (-1 : ℝ) 1, |(C (y, τ)).2| ≤ R + 1 := fun y hy => by
        have := ((hηP (hd' τ hτ)).1 y hy).1.2
        rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at this
        simpa using this.2.le
      have h2 := congrArg Prod.snd h
      simp only [Prod.snd_add] at h2
      have := Int.le_ceil (2 * (R + 1))
      rw [Finset.mem_Icc]
      constructor
      · have : ((-k₀ : ℤ) : ℝ) ≤ k := by
          push_cast
          linarith [abs_le.1 (hb y hy), abs_le.1 (hb r hr)]
        exact_mod_cast this
      · have : ((k : ℤ) : ℝ) ≤ (k₀ : ℤ) := by
          linarith [abs_le.1 (hb y hy), abs_le.1 (hb r hr)]
        exact_mod_cast this
    obtain ⟨h1, h2⟩ := (hηP (hd' τ hτ)).2 k hk (y, r) ⟨hy, hr⟩ h
    exact ⟨h1, rfl, h2⟩

end Manifold3.SeifertIsotopy.Thin
