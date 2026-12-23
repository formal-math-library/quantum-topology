/-
The linking numbers in bands with any numbers of twists.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistLinking

/-!
# The linking numbers when both bands are twisted

`Knot.TwistModel` gives the linking numbers of the core circles when the band in the plane
`y = 0` has one negative twist.  Here that band has any number `b` of twists.

## Main results

* `FarTopology.Rank.Base.linkingIntegral_side_side`: the value `b`.
* `FarTopology.Rank.Base.linkingIntegral_bottom_side`: the value `0`.
-/

open scoped ContDiff Topology
open Real Set Filter Knot Knot.TwistModel

noncomputable section

namespace FarTopology.Rank.Base

variable {δ : ℝ}

/-- The model of the turned push-off of the circle in the plane `y = 0`. -/
def turnedSide (b : ℤ) (δ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 + (1 - δ * cos (turnLift (5 * (1 - δ)) b t)) * sin t,
    δ * sin (turnLift (5 * (1 - δ)) b t),
    -((1 - δ * cos (turnLift (5 * (1 - δ)) b t)) * cos t)]

/-- The turned push-off of the circle in the plane `y = 0`: either it is not moved, or it is
turned about a point above it by the angle of the model. -/
theorem twist_sidePush (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) (t : ℝ) :
    (twist a b (sidePush δ t) = sidePush δ t ∧ sidePush δ t = turnedSide b δ t) ∨
    ∃ c w : ℝ, 0 < w ∧ cos t < 0 ∧ |(1 - δ) * sin t| < 1 / 2 ∧
      c = -((1 - δ) * cos t) + w ∧ -cos t ≤ c ∧
      twist a b (sidePush δ t) = !₂[2 + (1 - δ) * sin t,
        w * sin (turnLift (5 * (1 - δ)) b t),
        c - w * cos (turnLift (5 * (1 - δ)) b t)] := by
  have hA : sidePush δ t ∉ bottomRegion := fun h => by
    have := h.1
    simp [sidePush] at this
    nlinarith [neg_one_le_sin t, sin_le_one t]
  obtain ⟨hn, hp⟩ := cos_sin_turnLift (show 1 ≤ 5 * (1 - δ) by linarith) b t
  have still : cos (turnLift (5 * (1 - δ)) b t) = 1 →
      sin (turnLift (5 * (1 - δ)) b t) = 0 → sidePush δ t = turnedSide b δ t := fun e e' => by
    simp [sidePush, turnedSide, e, e']
  rcases le_or_gt 0 (cos t) with h | h
  · left
    refine ⟨twist_eq_self hA (notMem_sideRegion_of_nonpos ?_) a b, still (hp h).1 (hp h).2⟩
    simp [sidePush]
    nlinarith
  rcases le_or_gt (1 / 2) |(1 - δ) * sin t| with hs | hs
  · left
    refine ⟨twist_eq_self hA (fun hB => hs.not_gt ?_) a b, ?_⟩
    · simpa [sidePush] using hB.1
    · have hσ : cos (2 * π * (b : ℝ) * smoothTransition (1 / 2 + 5 * (1 - δ) * sin t)) = 1 ∧
          sin (2 * π * (b : ℝ) * smoothTransition (1 / 2 + 5 * (1 - δ) * sin t)) = 0 := by
        rcases le_abs.1 hs with h' | h'
        · rw [smoothTransition.one_of_one_le (by linarith), mul_one]
          exact cos_sin_int_mul_two_pi _
        · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
          simp
      exact still ((hn h).1.trans hσ.1) ((hn h).2.trans hσ.2)
  right
  set ρ := 1 - δ with hρ
  set c := sideHeight (2 + ρ * sin t) with hc
  have hbd : |2 + ρ * sin t - 2| < 1 / 2 := by rwa [add_sub_cancel_left]
  have hc0 : 17 / 20 ≤ c := sideHeight_lower hbd
  have hc2 : c ^ 2 = 1 - (ρ * sin t) ^ 2 := by
    rw [hc, sideHeight, sq_sqrt (by nlinarith [sq_lt_sq' (abs_lt.1 hs).1 (abs_lt.1 hs).2]),
      add_sub_cancel_left]
  have hρ0 : 0 ≤ ρ := by linarith
  have hle : -cos t ≤ c := by
    refine (le_sqrt (by linarith) (by nlinarith [sq_lt_sq' (abs_lt.1 hs).1 (abs_lt.1 hs).2])).2 ?_
    rw [add_sub_cancel_left]
    nlinarith [sin_sq_add_cos_sq t, mul_le_mul_of_nonneg_right
      (show ρ ^ 2 ≤ 1 by nlinarith) (sq_nonneg (sin t))]
  have hw : 0 < c + ρ * cos t := by nlinarith [neg_one_le_cos t]
  have hB : sidePush δ t ∈ sideRegion := by
    refine ⟨by simpa [sidePush] using hs, ?_⟩
    simp only [sidePush, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← hρ, ← hc]
    have e : (c + ρ * cos t) * (c - ρ * cos t) = 1 - ρ ^ 2 := by
      linear_combination hc2 - ρ ^ 2 * sin_sq_add_cos_sq t
    have e2 : c + ρ * cos t ≤ 1 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 17 / 20 ≤ c - ρ * cos t by nlinarith) hw.le]
    nlinarith
  refine ⟨c, c + ρ * cos t, hw, h, hs, by ring, hle, ?_⟩
  have hα : sideAngle b (sidePush δ t) =
      2 * π * (b : ℝ) * smoothTransition (1 / 2 + 5 * ρ * sin t) := by
    rw [sideAngle]
    simp only [sidePush, ← hρ, PiLp.toLp_apply, Matrix.cons_val_zero]
    ring_nf
  rw [twist_of_side hB, sideRot, hα, (hn h).1, (hn h).2]
  ext i
  fin_cases i <;> simp [sidePush, ← hρ, ← hc] <;> ring

/-- The model of the turned push-off is periodic. -/
theorem periodic_turnedSide (b : ℤ) (δ : ℝ) :
    Function.Periodic (turnedSide b δ) (2 * π) := fun t => by
  simp only [turnedSide, turnLift_add_two_pi, cos_add_two_pi, sin_add_two_pi]
  rw [mul_comm (2 * π) (b : ℝ), cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-- The model of the turned push-off is smooth. -/
theorem contDiff_turnedSide (b : ℤ) (h1 : δ < 1 / 10) : ContDiff ℝ ∞ (turnedSide b δ) := by
  have h := contDiff_turnLift (show 1 ≤ 5 * (1 - δ) by linarith) b
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [turnedSide] <;> fun_prop

/-- The circle in the plane `y = 0` links the model of its turned push-off `b` times. -/
theorem linkingIntegral_turnedSide (b : ℤ) (h0 : 0 < δ) (h1 : δ < 1 / 10) :
    linkingIntegral sideCircle (turnedSide b δ) = 4 * π * b := by
  set ψ : ℝ → ℝ := fun θ => -turnLift (5 * (1 - δ)) b (θ + π / 2) - π / 2 with hψd
  have hψ : ContDiff ℝ ∞ ψ :=
    (((contDiff_turnLift (by linarith) b).comp (contDiff_id.add contDiff_const)).neg).sub
      contDiff_const
  have hψp : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π * (b : ℝ) := fun t => by
    simp only [hψd]
    rw [show t + 2 * π + π / 2 = t + π / 2 + 2 * π by ring, turnLift_add_two_pi]
    ring
  have e := gaussLinking_windingModel hψ hψp h0 (by linarith)
  have hper : Function.Periodic (windingModel ψ δ) (2 * π) := fun t => by
    simp only [windingModel, hψp, cos_add_two_pi, sin_add_two_pi]
    rw [mul_comm (2 * π) (b : ℝ), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hsm : ContDiff ℝ 2 (windingModel ψ δ) := by
    have := hψ.of_le (ENat.LEInfty.out : (2 : WithTop ℕ∞) ≤ ∞)
    unfold windingModel
    fun_prop
  rw [← e,
    ← FramedTangleB.gaussLinking_quarterTurn GaussLinking.contDiff_planeCircle hsm
      GaussLinking.periodic_planeCircle hper
      (planeCircle_ne_windingModel ψ h0 (by linarith)),
    ← GaussLinking.gaussLinking_add_const _ _ _ ((2, 0, 0) : ℝ × ℝ × ℝ),
    ← GaussLinking.gaussLinking_comp_add (fun s => by
        simp only [GaussLinking.periodic_planeCircle s]) (fun t => by simp only [hper t])
      (-(π / 2)) (-(π / 2))]
  unfold linkingIntegral
  congr 1
  · funext t
    simp only [coords3_apply, sideCircle, GaussLinking.planeCircle, FramedTangleB.quarterTurn,
      Prod.mk_add_mk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · funext t
    simp only [coords3_apply, turnedSide, windingModel, FramedTangleB.quarterTurn, hψd,
      Prod.mk_add_mk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two, sub_add_cancel, sin_neg, cos_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> first | ring1 | (left; ring)

/-- The circle in the plane `y = 0` links its turned push-off `b` times. -/
theorem linkingIntegral_side_side (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) :
    linkingIntegral sideCircle (fun t => twist a b (sidePush δ t)) = 4 * π * b := by
  rw [← linkingIntegral_turnedSide b h0 h1]
  have hσ2 : ContDiff ℝ 2 fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => sideCircle s)
    (g₂ := fun u t => (1 - smoothTransition u) • twist a b (sidePush δ t) +
      smoothTransition u • turnedSide b δ t)
    ((contDiff_sideCircle.comp contDiff_snd).of_le ENat.LEInfty.out)
    (((contDiff_const.sub hσ2).smul (((contDiff_twist_sidePush h0 h1 a b).comp
      contDiff_snd).of_le ENat.LEInfty.out)).add
      (hσ2.smul (((contDiff_turnedSide b h1).comp contDiff_snd).of_le ENat.LEInfty.out)))
    (fun _ => periodic_sideCircle)
    (fun u t => by simp only [periodic_sidePush δ t, periodic_turnedSide b δ t])
    (fun u s t h => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg _
      have hv1 : v ≤ 1 := smoothTransition.le_one _
      rcases twist_sidePush h0 h1 a b t with ⟨e1, e2⟩ | ⟨c, w, hw, hc, hs, hcw, hle, e1⟩
      · rw [e1, ← e2, ← add_smul, sub_add_cancel, one_smul] at h
        have a0 : 2 + sin s = 2 + (1 - δ) * sin t :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
        have a2 : -cos s = -((1 - δ) * cos t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        have : (1 - δ) ^ 2 = 1 := by
          linear_combination sin_sq_add_cos_sq s - (sin s + (1 - δ) * sin t) * a0 +
            (cos s + (1 - δ) * cos t) * a2 - (1 - δ) ^ 2 * sin_sq_add_cos_sq t
        nlinarith
      rw [e1] at h
      set φ := turnLift (5 * (1 - δ)) b t with hφ
      have a0 : 2 + sin s = (1 - v) * (2 + (1 - δ) * sin t) +
          v * (2 + (1 - δ * cos φ) * sin t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have a1 : 0 = (1 - v) * (w * sin φ) + v * (δ * sin φ) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      have a2 : -cos s = (1 - v) * (c - w * cos φ) + v * -((1 - δ * cos φ) * cos t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      have hpos : 0 < (1 - v) * w + v * δ := by
        rcases hv0.eq_or_lt with hv | hv
        · rw [← hv]; linarith
        · nlinarith [mul_pos hv h0, mul_nonneg (sub_nonneg.2 hv1) hw.le]
      have hsin : sin φ = 0 := by
        have : sin φ * ((1 - v) * w + v * δ) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hpos.ne'
      have hs2 := sin_sq_add_cos_sq s
      have ht2 := sin_sq_add_cos_sq t
      rcases sq_eq_one_iff.1 (show cos φ ^ 2 = 1 by rw [cos_sq', hsin]; ring) with hcφ | hcφ
      · rw [hcφ] at a0 a2
        have b0 : sin s = (1 - δ) * sin t := by linarith
        have b2 : -cos s = -((1 - δ) * cos t) := by rw [a2, hcw]; ring
        have : (1 - δ) ^ 2 = 1 := by
          linear_combination hs2 - (sin s + (1 - δ) * sin t) * b0 +
            (cos s + (1 - δ) * cos t) * b2 - (1 - δ) ^ 2 * ht2
        nlinarith
      · rw [hcφ] at a0 a2
        have hcs : sin t ^ 2 < cos t ^ 2 := by
          have hρ : 4 / 5 ≤ (1 - δ) ^ 2 := by nlinarith only [h0, h1]
          have hsq := sq_lt_sq' (abs_lt.1 hs).1 (abs_lt.1 hs).2
          nlinarith only [hsq, mul_le_mul_of_nonneg_right hρ (sq_nonneg (sin t)), ht2]
        have dot : 1 < sin t * sin s + -cos t * -cos s := by
          have b0 : sin s = (1 - v) * ((1 - δ) * sin t) + v * ((1 + δ) * sin t) := by linarith
          have b2 : -cos s = (1 - v) * (c + w) + v * ((1 + δ) * -cos t) := by linarith
          rw [b0, b2]
          have e0 : (1 + δ) * -cos t ≤ c + w := by
            rw [show w = c + (1 - δ) * cos t by linarith only [hcw]]
            linarith only [hle]
          have e1 := mul_le_mul_of_nonneg_left e0 (show 0 ≤ -cos t by linarith only [hc])
          have e2 := mul_pos h0 (sub_pos.2 hcs)
          have d1 : 1 < (1 - δ) * sin t ^ 2 + -cos t * (c + w) := by
            linarith only [e1, e2, ht2]
          have e : sin t * ((1 - v) * ((1 - δ) * sin t) + v * ((1 + δ) * sin t)) +
              -cos t * ((1 - v) * (c + w) + v * ((1 + δ) * -cos t)) =
              (1 - v) * ((1 - δ) * sin t ^ 2 + -cos t * (c + w)) + v * (1 + δ) := by
            linear_combination (v * (1 + δ)) * ht2
          rw [e]
          rcases hv0.eq_or_lt with hv | hv
          · rw [← hv]; linarith only [d1]
          · have e3 := mul_le_mul_of_nonneg_left d1.le (sub_nonneg.2 hv1)
            have e4 := mul_pos hv h0
            linarith only [e3, e4]
        nlinarith only [dot, hs2, ht2, sq_nonneg (sin s - sin t), sq_nonneg (cos s - cos t)])
    0 1
  simpa [smoothTransition.zero, smoothTransition.one] using key

/-- The circle at height `-1` does not link the turned push-off of the other circle. -/
theorem linkingIntegral_bottom_side (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) :
    linkingIntegral bottomCircle (fun t => twist a b (sidePush δ t)) = 0 := by
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ 2 fun p : ℝ × ℝ => bottomCircle p.2 :=
    (contDiff_bottomCircle.comp contDiff_snd).of_le ENat.LEInfty.out
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => bottomCircle s)
    (g₂ := fun u t => (1 - smoothTransition u) • twist a b (sidePush δ t) +
      smoothTransition u • sidePush δ t)
    hb (((contDiff_const.sub hσ).smul (((contDiff_twist_sidePush h0 h1 a b).comp
      contDiff_snd).of_le ENat.LEInfty.out)).add
      (hσ.smul (((contDiff_sidePush δ).comp contDiff_snd).of_le ENat.LEInfty.out)))
    (fun _ => periodic_bottomCircle)
    (fun u t => by simp only [periodic_sidePush δ t])
    (fun u s t h => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg _
      have hv1 : v ≤ 1 := smoothTransition.le_one _
      rcases twist_sidePush h0 h1 a b t with ⟨e1, -⟩ | ⟨c, w, hw, hc, hs, hcw, -, e1⟩
      · rw [e1, ← add_smul, sub_add_cancel, one_smul] at h
        have a2 : -1 = -((1 - δ) * cos t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        nlinarith [cos_le_one t]
      · rw [e1] at h
        set φ := turnLift (5 * (1 - δ)) b t
        have a2 : -1 = (1 - v) * (c - w * cos φ) + v * -((1 - δ) * cos t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        have b : -((1 - δ) * cos t) ≤ c - w * cos φ := by nlinarith [cos_le_one φ]
        nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hv1)])
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, one_smul, zero_smul, add_zero,
    sub_self, zero_add] at k1
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => bottomCircle s)
    (g₂ := fun u t => sideCircleOf ((1 - δ) * (1 - smoothTransition u)) t) hb
    (contDiff_sideCircleOf (contDiff_const.mul (contDiff_const.sub smoothTransition.contDiff)))
    (fun _ => periodic_bottomCircle) (fun u => periodic_sideCircleOf _)
    (fun u s t h => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg _
      have hv1 : v ≤ 1 := smoothTransition.le_one _
      have a2 : -1 = -((1 - δ) * (1 - v) * cos t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      nlinarith [cos_le_one t, mul_nonneg (sub_nonneg.2 hv1) (show 0 ≤ 1 - δ by linarith)])
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, mul_one, sub_self,
    mul_zero] at k2
  rw [k1, show sidePush δ = sideCircleOf (1 - δ) from rfl, k2]
  unfold linkingIntegral
  rw [show (fun t => coords3 (sideCircleOf 0 t)) = fun _ => ((2, 0, 0) : ℝ × ℝ × ℝ) by
    funext t; simp [coords3_apply, sideCircleOf]]
  simp [GaussLinking.gaussLinking, GaussLinking.gaussIntegrand, GaussLinking.det3]

end FarTopology.Rank.Base

end
