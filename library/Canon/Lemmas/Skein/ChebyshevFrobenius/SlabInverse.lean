/-
The inverse of the height of the slab of the model of a crossing: it exists, and it is smooth in
the point of the plane and the height of the ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossMapBasic

/-!
# The inverse of the height of the slab

The model of a thickened crossing sends the point at the height `t` over the point `(X, Y)` of
the plane to the height `Skein.KCF.slabHeight r X Y t` of the ball, a strictly increasing
function of `t`.  This file inverts it: `Skein.KCF.slabInv r X Y z` is the height of the model at
which the slab over `(X, Y)` reaches the height `z` of the ball.

The heights reached over `(X, Y)` are exactly those with `|z| < r + hill X * hill Y`, since the
height of the slab tends to `±(r + hill X * hill Y)` at `±∞`; and the inverse is smooth in the
three variables there, by the inverse function theorem applied to
`(X, Y, t) ↦ (X, Y, slabHeight r X Y t)`.

## Main definitions

* `Skein.KCF.slabInv`: the inverse of the height of the slab.

## Main results

* `Skein.KCF.contDiffAt_invFun_of_deriv_ne_zero`: the inverse of a smooth family of injective
  functions of the line is smooth in the parameter and the value where the derivative does not
  vanish.
* `Skein.KCF.slabInv_slabHeight`, `Skein.KCF.slabHeight_slabInv`: the two inverse laws.
* `Skein.KCF.contDiffAt_slabInv`: the inverse is smooth in the three variables.
* `Skein.KCF.one_sub_hill_le`: the hill is flat near its top, `1 - hill Y ≤ 8 Y²` for
  `|Y| ≤ 1/2`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.KCF

/-! ### Inverses depending on parameters -/

/-- **The inverse of a family of injective functions depends smoothly on the parameter.**  Let
`F x t` be smooth in the parameter `x` and the real variable `t`, with every `F x` injective.
Where the derivative of `F x` at `t` does not vanish, the inverse `(x, s) ↦ (F x)⁻¹ s` is smooth
near `(x, F x t)`. -/
theorem contDiffAt_invFun_of_deriv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ → ℝ} (hF : ContDiff ℝ ∞ fun p : E × ℝ => F p.1 p.2)
    (hinj : ∀ x, Function.Injective (F x)) {x : E} {t : ℝ} (hd : deriv (F x) t ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => Function.invFun (F p.1) p.2) (x, F x t) := by
  set G : E × ℝ → ℝ := fun p => F p.1 p.2 with hG
  set Φ : E × ℝ → E × ℝ := fun p => (p.1, G p) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hF
  set DG : E × ℝ →L[ℝ] ℝ := fderiv ℝ G (x, t) with hDG
  have hGd : HasFDerivAt G DG (x, t) :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hpart : DG (0, 1) = deriv (F x) t := by
    have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hGd.comp_hasDerivAt t h1).deriv.symm
  have hd' : DG (0, 1) ≠ 0 := hpart ▸ hd
  have key : ∀ (a : E) (c : ℝ), DG (a, c) = DG (a, 0) + c * DG (0, 1) := fun a c => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    simp
  let A : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod DG
  let B : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
    ((DG (0, 1))⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
      DG.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))))
  have hAB : ∀ w, A (B w) = w := fun w => by
    refine Prod.ext rfl ?_
    change DG (w.1, (DG (0, 1))⁻¹ * (w.2 - DG (w.1, 0))) = w.2
    rw [key]
    field_simp
    ring
  have hBA : ∀ v, B (A v) = v := fun v => by
    refine Prod.ext rfl ?_
    change (DG (0, 1))⁻¹ * (DG v - DG (v.1, 0)) = v.2
    rw [show v = (v.1, v.2) from rfl, key v.1 v.2]
    field_simp
    ring
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.equivOfInverse A B hBA hAB
  have hΦd : HasFDerivAt Φ (e : E × ℝ →L[ℝ] E × ℝ) (x, t) := hasFDerivAt_fst.prodMk hGd
  have hΦat : ContDiffAt ℝ ∞ Φ (x, t) := hΦs.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hΦat.to_localInverse hΦd hn
  have hleft : ∀ᶠ p in 𝓝 (x, t),
      (fun q : E × ℝ => (q.1, Function.invFun (F q.1) q.2)) (Φ p) = p :=
    Eventually.of_forall fun p => by
      change (p.1, Function.invFun (F p.1) (F p.1 p.2)) = p
      rw [Function.leftInverse_invFun (hinj p.1)]
  have huniq := (hΦat.hasStrictFDerivAt' hΦd hn).localInverse_unique
    (g := fun q : E × ℝ => (q.1, Function.invFun (F q.1) q.2)) hleft
  have hΨ : ContDiffAt ℝ ∞ (fun q : E × ℝ => (q.1, Function.invFun (F q.1) q.2)) (Φ (x, t)) :=
    hinv.congr_of_eventuallyEq huniq
  exact contDiffAt_snd.comp (x, F x t) hΨ

/-! ### The limits of the heights -/

/-- The level tends to `r` at `+∞`. -/
theorem tendsto_level_atTop (r : ℝ) : Tendsto (level r) atTop (𝓝 r) := by
  have h1 : Tendsto (fun t : ℝ => Real.sin (Real.arctan t)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => Real.sin (Real.arctan t)) atTop
        (𝓝 (Real.sin (Real.pi / 2))) := (Real.continuous_sin.tendsto (Real.pi / 2)).comp
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    rwa [Real.sin_pi_div_two] at h2
  have h3 : level r = fun t => r * Real.sin (Real.arctan t) := by
    funext t
    rw [Real.sin_arctan, level, sq, mul_div_assoc]
  rw [h3]
  simpa using h1.const_mul r

/-- The level tends to `-r` at `-∞`. -/
theorem tendsto_level_atBot (r : ℝ) : Tendsto (level r) atBot (𝓝 (-r)) := by
  have h1 : Tendsto (fun t : ℝ => Real.sin (Real.arctan t)) atBot (𝓝 (-1)) := by
    have h2 : Tendsto (fun t : ℝ => Real.sin (Real.arctan t)) atBot
        (𝓝 (Real.sin (-(Real.pi / 2)))) := (Real.continuous_sin.tendsto (-(Real.pi / 2))).comp
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    rwa [Real.sin_neg, Real.sin_pi_div_two] at h2
  have h3 : level r = fun t => r * Real.sin (Real.arctan t) := by
    funext t
    rw [Real.sin_arctan, level, sq, mul_div_assoc]
  rw [h3]
  simpa using h1.const_mul r

/-- The height of the slab over `(X, Y)` tends to `r + hill X * hill Y` at `+∞`. -/
theorem tendsto_slabHeight_atTop (r X Y : ℝ) :
    Tendsto (slabHeight r X Y) atTop (𝓝 (r + hill X * hill Y)) := by
  refine ((tendsto_level_atTop r).add_const _).congr' ?_
  filter_upwards [eventually_ge_atTop (2 / 3 : ℝ)] with t ht
  rw [slabHeight, tilt_of_ge ht, one_mul]

/-- The height of the slab over `(X, Y)` tends to `-r - hill X * hill Y` at `-∞`. -/
theorem tendsto_slabHeight_atBot (r X Y : ℝ) :
    Tendsto (slabHeight r X Y) atBot (𝓝 (-r - hill X * hill Y)) := by
  refine ((tendsto_level_atBot r).sub_const _).congr' ?_
  filter_upwards [eventually_le_atBot (-(2 / 3) : ℝ)] with t ht
  rw [slabHeight, tilt_of_le ht, neg_one_mul, sub_eq_add_neg]

/-- The height of the slab is smooth in the three variables. -/
theorem contDiff_slabHeight (r : ℝ) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => slabHeight r p.1.1 p.1.2 p.2 :=
  ((contDiff_level r).comp contDiff_snd).add (((contDiff_tilt).comp contDiff_snd).mul
    ((contDiff_hill.comp (contDiff_fst.comp contDiff_fst)).mul
      (contDiff_hill.comp (contDiff_snd.comp contDiff_fst))))

/-- The derivative of the height of the slab in the height of the model is positive. -/
theorem deriv_slabHeight_pos {r : ℝ} (hr : 0 < r) (X Y t : ℝ) :
    0 < deriv (slabHeight r X Y) t := by
  have h1 : DifferentiableAt ℝ (level r) t :=
    ((contDiff_level r).differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ tilt t := (contDiff_tilt.differentiable (by simp)).differentiableAt
  have h3 : deriv (slabHeight r X Y) t = deriv (level r) t + deriv tilt t * (hill X * hill Y) :=
    ((h1.hasDerivAt).add ((h2.hasDerivAt).mul_const (hill X * hill Y))).deriv
  rw [h3]
  exact add_pos_of_pos_of_nonneg (deriv_level_pos hr t)
    (mul_nonneg monotone_tilt.deriv_nonneg (mul_nonneg (hill_nonneg X) (hill_nonneg Y)))

/-! ### The inverse of the height -/

/-- The height of the model at which the slab over the point `(X, Y)` reaches the height `z` of
the ball: the inverse of `slabHeight r X Y`. -/
def slabInv (r X Y z : ℝ) : ℝ :=
  Function.invFun (slabHeight r X Y) z

/-- The inverse of the height of the slab is a left inverse of the height. -/
theorem slabInv_slabHeight {r : ℝ} (hr : 0 < r) (X Y t : ℝ) :
    slabInv r X Y (slabHeight r X Y t) = t :=
  Function.leftInverse_invFun (strictMono_slabHeight hr X Y).injective t

/-- The heights `z` of the ball with `|z| < r + hill X * hill Y` are reached by the slab over
`(X, Y)`: there the inverse of the height of the slab is a right inverse of the height. -/
theorem slabHeight_slabInv {r X Y z : ℝ} (hz : |z| < r + hill X * hill Y) :
    slabHeight r X Y (slabInv r X Y z) = z := by
  have hc : Continuous (slabHeight r X Y) :=
    (contDiff_slabHeight r).continuous.comp (Continuous.prodMk_right (X, Y))
  obtain ⟨a, ha⟩ := ((tendsto_slabHeight_atBot r X Y).eventually_lt_const
    (show -r - hill X * hill Y < z by linarith [(abs_lt.1 hz).1])).exists
  obtain ⟨b, hb⟩ := ((tendsto_slabHeight_atTop r X Y).eventually_const_lt (abs_lt.1 hz).2).exists
  exact Function.invFun_eq (mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩)

/-- The inverse of the height of the slab is smooth in the three variables on the open set
`|z| < r + hill X * hill Y`. -/
theorem contDiffAt_slabInv {r : ℝ} (hr : 0 < r) {X Y z : ℝ} (hz : |z| < r + hill X * hill Y) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => slabInv r p.1 p.2.1 p.2.2) (X, Y, z) := by
  have h1 := contDiffAt_invFun_of_deriv_ne_zero (F := fun a : ℝ × ℝ => slabHeight r a.1 a.2)
    (contDiff_slabHeight r) (fun a => (strictMono_slabHeight hr a.1 a.2).injective)
    (x := (X, Y)) (t := slabInv r X Y z) (deriv_slabHeight_pos hr X Y _).ne'
  rw [show slabHeight r (X, Y).1 (X, Y).2 (slabInv r X Y z) = z from slabHeight_slabInv hz] at h1
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) (X, Y, z) :=
    ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact h1.comp (X, Y, z) h2

/-! ### The hill near its top -/

/-- Near the top the hill is flat: `1 - hill Y ≤ 8 Y²` for `|Y| ≤ 1/2`. -/
theorem one_sub_hill_le {Y : ℝ} (hY : |Y| ≤ 1 / 2) : 1 - hill Y ≤ 8 * Y ^ 2 := by
  rcases eq_or_ne Y 0 with rfl | hY0
  · simp [hill_zero]
  have hq : 0 < Y * Y := mul_self_pos.2 hY0
  have hq' : Y * Y ≤ 1 / 4 := by
    have := abs_le.1 hY
    nlinarith
  have hA : expNegInvGlue (Y * Y) ≤ Y * Y := by
    have h1 : expNegInvGlue (Y * Y) = (Real.exp (Y * Y)⁻¹)⁻¹ := by
      simp [expNegInvGlue, not_le.2 hq, Real.exp_neg]
    rw [h1]
    refine inv_le_of_inv_le₀ hq ?_
    linarith [Real.add_one_le_exp (Y * Y)⁻¹]
  have hB : 1 / 8 ≤ expNegInvGlue (1 - Y * Y) := by
    have h1 : expNegInvGlue (1 - Y * Y) = (Real.exp (1 - Y * Y)⁻¹)⁻¹ := by
      simp [expNegInvGlue, show ¬1 - Y * Y ≤ 0 by linarith, Real.exp_neg]
    have h2 : (1 - Y * Y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h3 : Real.exp (1 - Y * Y)⁻¹ ≤ 8 := by
      refine (Real.exp_le_exp.2 h2).trans ?_
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h5]
      nlinarith [Real.exp_pos 1]
    rw [h1, one_div]
    exact inv_anti₀ (Real.exp_pos _) h3
  have hden := Real.smoothTransition.pos_denom (1 - Y * Y)
  have h1 : 1 - hill Y = expNegInvGlue (Y * Y) /
      (expNegInvGlue (1 - Y * Y) + expNegInvGlue (1 - (1 - Y * Y))) := by
    rw [hill, Real.smoothTransition, eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne',
      sub_sub_cancel]
    ring
  rw [h1, sub_sub_cancel, div_le_iff₀ (by rwa [sub_sub_cancel] at hden)]
  nlinarith [expNegInvGlue.nonneg (Y * Y)]

end Skein.KCF
