/-
The heights moved along the squashing, with the width varying.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashVelocity
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularPropagator

/-!
# Moved heights

Along the segments of the squashing a height and the height of its image are homogeneous of
degree one in height and width, and beyond one width they are the height and its absolute value.
So they are continuous up to width zero, their derivatives in the height are bounded and their
derivatives in the time are bounded multiples of the width.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.movedHeights`: both heights, at width zero `(a, |a|)`.
* `QuantisationTheory.BVBFV.ClusterLimit.movedRates`: their derivatives in height and time of
  width one.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.squashPath_eq_movedHeights`,
  `imageHeightPath_eq_movedHeights`
* `QuantisationTheory.BVBFV.ClusterLimit.continuousOn_movedHeights`
* `QuantisationTheory.BVBFV.ClusterLimit.hasFDerivAt_movedHeights`, `exists_movedRates_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Topology ContDiff
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- The moved height and the height of the image of width one. -/
def unitMove (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 + (signedSquash 1 w.1 - w.1) * Real.smoothTransition w.2,
    profile 1 w.1 + (squashHeight 1 w.1 0 + squashHeight 1 (-w.1) 0 - profile 1 w.1) *
      Real.smoothTransition w.2)

/-- The moved height and the height of the image of width `ε` at height and time `w`; at width zero
the height and its absolute value. -/
def movedHeights (ε : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < ε then ε • unitMove (w.1 / ε, w.2) else (w.1, |w.1|)

/-- The derivatives of width one at the height and time scaled to width `ε`. -/
def movedRates (ε : ℝ) (w : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (fderiv ℝ unitMove (w.1 / ε, w.2) (1, 0), fderiv ℝ unitMove (w.1 / ε, w.2) (0, 1))

theorem contDiff_unitMove : ContDiff ℝ ∞ unitMove := by
  have hsq : ContDiff ℝ ∞ fun a : ℝ => squashHeight 1 a 0 :=
    isFlat_squashHeight.1.comp_contDiff (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      fun _ => zero_lt_one (α := ℝ)
  exact (contDiff_fst.add (((contDiff_signedSquash_one.comp contDiff_fst).sub contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp contDiff_snd))).prodMk
      (((contDiff_profile 1).comp contDiff_fst).add ((((hsq.comp contDiff_fst).add
        (hsq.comp contDiff_fst.neg)).sub ((contDiff_profile 1).comp contDiff_fst)).mul
          (Real.smoothTransition.contDiff.comp contDiff_snd)))

/-- Beyond one width the heights are not moved. -/
theorem unitMove_of_one_le {w : ℝ × ℝ} (hw : 1 ≤ |w.1|) : unitMove w = (w.1, |w.1|) := by
  have h : squashHeight 1 w.1 0 + squashHeight 1 (-w.1) 0 = |w.1| := by
    rcases le_total 0 w.1 with h0 | h0
    · rw [abs_of_nonneg h0] at hw ⊢
      rw [squashHeight_of_nonpos one_pos (neg_nonpos.2 h0), squashHeight_of_width_le one_pos hw,
        add_zero]
    · rw [abs_of_nonpos h0] at hw ⊢
      rw [squashHeight_of_nonpos one_pos h0, squashHeight_of_width_le one_pos hw, zero_add]
  rw [unitMove, signedSquash_of_le_abs one_pos hw, h, profile_of_le_abs one_pos hw]
  simp

theorem movedHeights_zero (w : ℝ × ℝ) : movedHeights 0 w = (w.1, |w.1|) :=
  if_neg (lt_irrefl 0)

/-- The moved heights in the squashing of a width. -/
theorem movedHeights_of_pos {ε : ℝ} (hε : 0 < ε) (a s : ℝ) :
    movedHeights ε (a, s) = (a + (signedSquash ε a - a) * Real.smoothTransition s,
      profile ε a + (squashHeight ε a 0 + squashHeight ε (-a) 0 - profile ε a) *
        Real.smoothTransition s) := by
  have hp : profile ε a = ε * profile 1 (a / ε) := by simp [profile]
  have hq : ∀ b, squashHeight ε b 0 = ε * squashHeight 1 (b / ε) 0 := fun b => by
    simp [squashHeight]
  have hσ := signedSquash_eq_mul ε a
  rw [movedHeights, if_pos hε]
  refine Prod.ext ?_ ?_
  · simp only [unitMove, Prod.smul_mk, smul_eq_mul, hσ]
    field_simp
  · simp only [unitMove, Prod.smul_mk, smul_eq_mul, hp, hq, neg_div]
    ring

/-- The squashing moves a point of the collar to its moved height. -/
theorem squashPath_eq_movedHeights {M : Type} {S : Type*} {V : Set M} {B : S × ℝ → M} {p : M → S}
    {t : M → ℝ} {ε : ℝ} (hε : 0 < ε) {y : M} (hy : y ∈ V) (s : ℝ) :
    squashPath V B p t ε (y, s) = B (p y, (movedHeights ε (t y, s)).1) := by
  rw [movedHeights_of_pos hε, squashPath, if_pos hy]

/-- The height of the image along the squashing. -/
theorem imageHeightPath_eq_movedHeights {M : Type} {t : M → ℝ} {ε : ℝ} (hε : 0 < ε) (y : M)
    (s : ℝ) : imageHeightPath t ε (y, s) = (movedHeights ε (t y, s)).2 := by
  rw [movedHeights_of_pos hε]
  rfl

/-- **The moved heights are continuous up to width zero** on the times of the segment. -/
theorem continuousOn_movedHeights :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => movedHeights q.1 q.2) (Ici 0 ×ˢ univ ×ˢ Icc 0 1) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun w : ℝ × ℝ => unitMove w - (w.1, |w.1|))
      (contDiff_unitMove.continuous.sub (continuous_fst.prodMk continuous_fst.abs)).continuousOn
  have hbound : ∀ q ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖movedHeights q.1 q.2 - (q.2.1, |q.2.1|)‖ ≤ q.1 * max C 0 := by
    rintro ⟨ε, a, s⟩ ⟨hε, -, hs⟩
    rcases (show (0 : ℝ) ≤ ε from hε).eq_or_lt with rfl | hε
    · simp [movedHeights_zero]
    have hid : (a, |a|) = ε • ((a / ε, |a / ε|) : ℝ × ℝ) := by
      rw [abs_div, abs_of_pos hε]
      simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
    show ‖movedHeights ε (a, s) - (a, |a|)‖ ≤ _
    rw [movedHeights, if_pos hε, hid, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    rcases le_total |a / ε| 1 with h | h
    · exact (hC (a / ε, s) ⟨abs_le.1 h, hs⟩).trans (le_max_left _ _)
    · rw [unitMove_of_one_le (w := (a / ε, s)) h]
      simp
  intro q hq
  rcases (show (0 : ℝ) ≤ q.1 from hq.1).eq_or_lt with h0 | h0
  · have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => movedHeights q.1 q.2 - (q.2.1, |q.2.1|))
        (𝓝[Ici 0 ×ˢ univ ×ˢ Icc 0 1] q) (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
      have h := ((continuous_fst (X := ℝ) (Y := ℝ × ℝ)).mul
        (continuous_const (y := max C 0))).continuousWithinAt
        (s := Ici 0 ×ˢ univ ×ˢ Icc (0 : ℝ) 1) (x := q)
      simpa [ContinuousWithinAt, ← h0, Pi.mul_def] using h
    have h2 := h1.add ((continuous_snd.fst.prodMk (continuous_snd.fst.abs :
      Continuous fun q : ℝ × ℝ × ℝ => |q.2.1|)).continuousWithinAt
        (s := Ici 0 ×ˢ univ ×ˢ Icc (0 : ℝ) 1) (x := q))
    simpa [ContinuousWithinAt, ← h0, movedHeights_zero] using h2
  · refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1 • unitMove (q.2.1 / q.1, q.2.2)) q :=
      continuousAt_fst.smul (contDiff_unitMove.continuous.continuousAt.comp
        ((continuousAt_snd.fst.div continuousAt_fst h0.ne').prodMk continuousAt_snd.snd))
    exact hc.congr ((continuousAt_fst.eventually (lt_mem_nhds h0)).mono
      fun q' h => (if_pos h).symm)

/-- **The derivative**: in the height a rate, in the time the width times a rate. -/
theorem hasFDerivAt_movedHeights {ε : ℝ} (hε : 0 < ε) (w : ℝ × ℝ) :
    HasFDerivAt (movedHeights ε)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (movedRates ε w).1 +
        ε • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (movedRates ε w).2) w := by
  set D := fderiv ℝ unitMove (w.1 / ε, w.2)
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : L w = (w.1 / ε, w.2) := by simp [L, inv_mul_eq_div]
  have h : HasFDerivAt (fun w => ε • unitMove (L w)) (ε • D.comp L) w := by
    refine (HasFDerivAt.comp (g := unitMove) (g' := D) (f := ⇑L) w ?_ L.hasFDerivAt).const_smul ε
    rw [hL]
    exact (contDiff_unitMove.differentiable (by simp) _).hasFDerivAt
  have heq : ε • D.comp L = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (movedRates ε w).1 +
      ε • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (movedRates ε w).2 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : L x = (ε⁻¹ * x.1) • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [L]
    simp only [movedRates, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hx, map_add, map_smul, smul_add, smul_smul,
      mul_inv_cancel_left₀ hε.ne']
    rfl
  rw [← heq]
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [movedHeights, if_pos hε, L, inv_mul_eq_div]

/-- The rates are continuous at positive widths. -/
theorem continuousAt_movedRates {q : ℝ × ℝ × ℝ} (hq : 0 < q.1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => movedRates q.1 q.2) q := by
  have h := (contDiff_unitMove.continuous_fderiv (by simp)).continuousAt.comp
    (f := fun q : ℝ × ℝ × ℝ => (q.2.1 / q.1, q.2.2))
    ((continuousAt_snd.fst.div continuousAt_fst hq.ne').prodMk continuousAt_snd.snd)
  exact (h.clm_apply continuousAt_const).prodMk (h.clm_apply continuousAt_const)

/-- **The rates are bounded** on the times of the segment. -/
theorem exists_movedRates_le : ∃ C : ℝ, ∀ ε w, w.2 ∈ Icc (0 : ℝ) 1 → ‖movedRates ε w‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (contDiff_unitMove.continuous_fderiv (by simp)).continuousOn
  set F := ContinuousLinearMap.fst ℝ ℝ ℝ
  set D := max C (max ‖F.prod F‖ ‖F.prod (-F)‖)
  have hD : ∀ b : ℝ × ℝ, b.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ unitMove b‖ ≤ D := fun b hb => by
    by_cases h : |b.1| ≤ 1
    · exact (hC _ ⟨abs_le.1 h, hb⟩).trans (le_max_left _ _)
    rw [not_le] at h
    have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 b, 1 ≤ |x.1| :=
      (continuous_fst.abs.continuousAt.eventually (lt_mem_nhds h)).mono fun x hx => le_of_lt hx
    rcases lt_abs.1 h with hp | hp
    · have he : unitMove =ᶠ[𝓝 b] F.prod F := by
        filter_upwards [hev, continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with x hx hx'
        rw [unitMove_of_one_le hx, abs_of_pos (zero_lt_one.trans hx')]
        rfl
      rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have he : unitMove =ᶠ[𝓝 b] F.prod (-F) := by
        filter_upwards [hev, continuous_fst.neg.continuousAt.eventually (lt_mem_nhds hp)]
          with x hx hx'
        rw [unitMove_of_one_le hx,
          abs_of_neg (show x.1 < 0 by linarith [show 1 < -x.1 from hx'])]
        rfl
      rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
      exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, fun ε w hw => ?_⟩
  have h1 : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ unitMove (w.1 / ε, w.2) v‖ ≤ D := fun v hv =>
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      (hD _ hw))
  exact max_le (h1 _ (by simp)) (h1 _ (by simp))

end QuantisationTheory.BVBFV.ClusterLimit

end
