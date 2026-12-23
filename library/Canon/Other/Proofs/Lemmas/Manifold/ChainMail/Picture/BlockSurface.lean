import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockLegs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetCell

/-!
# The height in the model of a block

In the model of a block the height is a function of the point in space alone, positively
homogeneous and smooth off the axes of the legs.

## Main definitions

* `Canon.ChainMail.blockGauge`: the height as a function on space.

## Main results

* `Canon.ChainMail.blockGauge_blockMap`, `Canon.ChainMail.contDiffAt_blockGauge`,
  `Canon.ChainMail.fderiv_blockGauge_self`, `Canon.ChainMail.exists_fderiv_blockGauge_up`.
-/

open Set Real
open scoped Topology ContDiff

noncomputable section

namespace Canon.ChainMail

/-- The height at a point of space. -/
def blockGauge (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖x‖ / blockShape x

variable {x : EuclideanSpace ℝ (Fin 3)}

lemma legBulge_zero : legBulge 0 = -1 := by
  rw [legBulge, legShare, sqrt_zero, smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

lemma blockShape_smul {t : ℝ} (ht : t ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    blockShape (t • x) = blockShape x := by
  simp only [blockShape, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_add, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 ht),
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

lemma blockShape_mirrorPoint (x : EuclideanSpace ℝ (Fin 3)) :
    blockShape (mirrorPoint x) = blockShape x := by
  simp only [blockShape, norm_mirrorPoint]
  simp [mirrorPoint]

/-- On the axes of the legs the height is zero. -/
lemma blockShape_axis (h : x 2 = 0 ∧ (x 0 = 0 ∨ x 1 = 0)) (hx : x ≠ 0) : blockShape x = 0 := by
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h.1]
  have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hone : legBulge 1 = 0 := legBulge_of_large (by norm_num)
  rcases h.2 with e | e <;>
  · rw [hn] at hne
    simp [e] at hne
    simp [blockShape, hn, h.1, e, hne, legBulge_zero, hone]

lemma off_axes_of_blockGauge_pos (h : 0 < blockGauge x) :
    x ≠ 0 ∧ 0 < x 1 ^ 2 + x 2 ^ 2 ∧ 0 < x 0 ^ 2 + x 2 ^ 2 := by
  have hx : x ≠ 0 := fun e => by simp [blockGauge, e] at h
  refine ⟨hx, ?_, ?_⟩ <;> by_contra! hle
  · rw [blockGauge, blockShape_axis ⟨by nlinarith [sq_nonneg (x 1)],
      .inr (by nlinarith [sq_nonneg (x 2)])⟩ hx, div_zero] at h
    exact lt_irrefl 0 h
  · rw [blockGauge, blockShape_axis ⟨by nlinarith [sq_nonneg (x 0)],
      .inl (by nlinarith [sq_nonneg (x 2)])⟩ hx, div_zero] at h
    exact lt_irrefl 0 h

lemma contDiffAt_legBulge {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ legBulge s := by
  have hsq := contDiffAt_sqrt (n := ∞) hs.ne'
  have h8 : (8 : ℝ) * √s ≠ 0 := by positivity
  have hshare : ContDiff ℝ ∞ legShare :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (contDiffAt_const.sub (hshare.contDiffAt.comp s hsq)).mul
    ((contDiffAt_const.div (contDiffAt_const.mul hsq) h8).sub contDiffAt_const)

/-- The surface comes down to the sphere away from the axis. -/
lemma antitoneOn_legBulge : AntitoneOn legBulge (Ioi 0) := by
  intro s hs t ht hst
  have h := sqrt_le_sqrt hst
  have hs0 := sqrt_pos.2 (mem_Ioi.1 hs)
  rcases le_or_gt (1 / 8 : ℝ) √t with h' | h'
  · calc legBulge t = 0 := by
          rw [legBulge, legShare, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
      _ ≤ legBulge s := legBulge_nonneg s hs
  · have ht0 := sqrt_pos.2 (mem_Ioi.1 ht)
    refine mul_le_mul (sub_le_sub_left (smoothTransition.monotone (by linarith)) _)
      (sub_le_sub_right (one_div_le_one_div_of_le (by positivity) (by linarith)) _) ?_
      (sub_nonneg.2 (smoothTransition.le_one _))
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith

/-- Where it is positive the height is smooth. -/
theorem contDiffAt_blockGauge (h : 0 < blockGauge x) : ContDiffAt ℝ ∞ blockGauge x := by
  obtain ⟨hx, h1, h2⟩ := off_axes_of_blockGauge_pos h
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hpart : ∀ a b : Fin 3, 0 < x a ^ 2 + x b ^ 2 →
      ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) =>
        legBulge ((y a ^ 2 + y b ^ 2) / ‖y‖ ^ 2)) x := fun a b hab =>
    (contDiffAt_legBulge (div_pos hab (by positivity))).comp (g := legBulge)
      (f := fun y : EuclideanSpace ℝ (Fin 3) => (y a ^ 2 + y b ^ 2) / ‖y‖ ^ 2) x (ContDiffAt.div
      (show ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y a ^ 2 + y b ^ 2) x by fun_prop)
      (contDiff_norm_sq ℝ).contDiffAt hn)
  have hQ := one_le_blockShape h1 h2
  exact (contDiffAt_norm ℝ hx).div ((contDiffAt_const.add (hpart 1 2 h1)).add (hpart 0 2 h2))
    (by linarith)

/-- The height grows in proportion along rays, so its derivative is nowhere zero where it is
positive. -/
theorem fderiv_blockGauge_self (h : 0 < blockGauge x) :
    fderiv ℝ blockGauge x x = blockGauge x := by
  have hd : HasFDerivAt blockGauge (fderiv ℝ blockGauge x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((contDiffAt_blockGauge h).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have h2 : HasDerivAt (fun t : ℝ => blockGauge (t • x)) (blockGauge x) 1 := by
    refine ((hasDerivAt_id (1 : ℝ)).mul_const (blockGauge x)).congr_of_eventuallyEq ?_
      |>.congr_deriv (one_mul _)
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [blockGauge, blockShape_smul ht.ne', norm_smul, Real.norm_of_nonneg ht.le, id, blockGauge,
      mul_div_assoc]
  simpa using h1.unique h2

/-- Upwards the height grows above the equator and falls below it. -/
theorem exists_fderiv_blockGauge_up (h : 0 < blockGauge x) :
    ∃ k > 0, fderiv ℝ blockGauge x (EuclideanSpace.single 2 1) = k * x 2 := by
  obtain ⟨hx, h1, h2⟩ := off_axes_of_blockGauge_pos h
  set up : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with hup
  set N : ℝ → ℝ := fun t => x 0 ^ 2 + x 1 ^ 2 + (x 2 + t) ^ 2 with hN
  have hN0 : 0 < N 0 := by simp only [hN, add_zero]; nlinarith [sq_nonneg (x 0)]
  have hsq : ∀ t, ‖x + t • up‖ ^ 2 = N t := fun t => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hup, hN]
  have hz : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2) (2 * x 2) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).fun_pow 2).congr_deriv (by simp)
  have hdN : HasDerivAt N (2 * x 2) 0 := hz.const_add _
  have hbulge : ∀ a : Fin 3, a ≠ 2 → 0 < x a ^ 2 + x 2 ^ 2 → ∃ c ≤ 0,
      HasDerivAt (fun t => legBulge ((x a ^ 2 + (x 2 + t) ^ 2) / N t)) (c * x 2) 0 := by
    intro a ha hpos
    set s := (x a ^ 2 + (x 2 + 0) ^ 2) / N 0 with hs
    have hs0 : 0 < s := div_pos (by simpa using hpos) hN0
    have hd := ((contDiffAt_legBulge hs0).differentiableAt (by simp)).hasDerivAt
    have hle : deriv legBulge s ≤ 0 := by
      rw [← derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 hs0)]
      exact antitoneOn_legBulge.derivWithin_nonpos
    have hnum : 0 ≤ N 0 - (x a ^ 2 + (x 2 + 0) ^ 2) := by
      rw [hN]
      fin_cases a
      · simp [sq_nonneg]
      · simp [sq_nonneg]
      · exact absurd rfl ha
    refine ⟨deriv legBulge s * (2 * (N 0 - (x a ^ 2 + (x 2 + 0) ^ 2)) / N 0 ^ 2),
      mul_nonpos_of_nonpos_of_nonneg hle (by positivity), ?_⟩
    have hd' : HasDerivAt (fun t => (x a ^ 2 + (x 2 + t) ^ 2) / N t)
        (2 * (N 0 - (x a ^ 2 + (x 2 + 0) ^ 2)) / N 0 ^ 2 * x 2) 0 :=
      ((hz.const_add _).div hdN hN0.ne').congr_deriv (by ring)
    exact (hd.comp (0 : ℝ) hd').congr_deriv (mul_assoc _ _ _).symm
  obtain ⟨c1, hc1, d1⟩ := hbulge 1 (by decide) h1
  obtain ⟨c2, hc2, d2⟩ := hbulge 0 (by decide) h2
  have hQ := one_le_blockShape h1 h2
  have hline : HasDerivAt (fun t : ℝ => x + t • up) up 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const up).const_add x
  have hF : HasDerivAt (fun t : ℝ => blockGauge (x + t • up)) (fderiv ℝ blockGauge x up) 0 := by
    have hd : HasFDerivAt blockGauge (fderiv ℝ blockGauge x) (x + (0 : ℝ) • up) := by
      rw [zero_smul, add_zero]
      exact ((contDiffAt_blockGauge h).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt (f := fun t : ℝ => x + t • up) (0 : ℝ) hline
  have e : ∀ t : ℝ, blockGauge (x + t • up) = √(N t) /
      (1 + legBulge ((x 1 ^ 2 + (x 2 + t) ^ 2) / N t) +
        legBulge ((x 0 ^ 2 + (x 2 + t) ^ 2) / N t)) := fun t => by
    rw [blockGauge, blockShape, hsq, ← hsq t, sqrt_sq (norm_nonneg _)]
    simp [hup]
  have hQ' : blockShape x = 1 + legBulge ((x 1 ^ 2 + (x 2 + 0) ^ 2) / N 0) +
      legBulge ((x 0 ^ 2 + (x 2 + 0) ^ 2) / N 0) := by
    rw [blockShape, ← hsq 0]; simp
  have hG := (hdN.sqrt hN0.ne').div ((d1.const_add 1).add d2)
    (by rw [Pi.add_apply, ← hQ']; positivity)
  rw [show (fun t : ℝ => blockGauge (x + t • up)) = _ from funext e] at hF
  rw [hF.unique hG]
  simp only [Pi.add_apply, ← hQ']
  have hr : 0 < √(N 0) := sqrt_pos.2 hN0
  refine ⟨(blockShape x / √(N 0) - √(N 0) * (c1 + c2)) / blockShape x ^ 2, ?_, by field_simp⟩
  refine div_pos ?_ (by nlinarith)
  have := mul_nonpos_of_nonneg_of_nonpos hr.le (add_nonpos hc1 hc2)
  have := div_pos (zero_lt_one.trans_le hQ) hr
  linarith

variable {u : Fin 4 → ℝ}

/-- The model takes each surface of constant height to that of the same height. -/
theorem blockGauge_blockMap (positive : Bool) (hu : u ∈ stdSimplex ℝ (Fin 4)) :
    blockGauge (blockMap positive u) = blockHeight u := by
  suffices h : blockGauge (positiveModel u) = blockHeight u by
    cases positive
    · simpa [blockMap, blockGauge, norm_mirrorPoint, blockShape_mirrorPoint] using h
    · exact h
  obtain ⟨hμ, hle, hp⟩ := faceGauge_scaled_le hu (nearestFace_le u)
  rw [positiveModel, blockHeight]
  set i := nearestFace u
  rcases hμ.eq_or_lt with h | h
  · rw [show faceGauge (legTurn i) (faceCoord i u) = 0 by
      linarith [faceGauge_nonneg (legTurn i) (faceCoord i u)]]
    simp [conePoint, ← h, blockGauge]
  have hC : faceGauge (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u) =
      (1 - 4 * u i)⁻¹ * faceGauge (legTurn i) (faceCoord i u) :=
    faceGauge_smul (inv_nonneg.2 h.le) _
  rcases (faceGauge_nonneg (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u)).eq_or_lt with h0 | h0
  · have hz : faceGauge (legTurn i) (faceCoord i u) = 0 := by
      rw [hC, eq_comm, mul_eq_zero] at h0
      exact h0.resolve_left (inv_ne_zero h.ne')
    rw [conePoint_straight h rfl (by rw [← h0]; norm_num), hz]
    simp only [zero_div, zero_smul, add_zero, blockGauge]
    rw [blockShape_axis ?_ (smul_ne_zero (by
        rw [← h0, axialShare_of_le (by norm_num)]; positivity) fun e => ?_), div_zero]
    · generalize i = j
      fin_cases j <;> simp [legAxis]
    · exact cellVector_ne_zero i 0 (by rw [cellVector_zero, e])
  · rw [conePoint, faceImage_eq i hp h0, smul_smul, blockGauge]
    set v := cellVector i (cellPoint (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u))
    obtain ⟨he, -⟩ := planeGauge_cellPoint_le i hp
    obtain ⟨n1, n2⟩ := cellVector_off_axes i he (cellPoint_ne_zero i hp h0)
    have hQ : 0 < blockShape v := zero_lt_one.trans_le (one_le_blockShape n1 n2)
    have hv : 0 < ‖v‖ := norm_pos_iff.2 (cellVector_ne_zero _ _)
    have ht := mul_pos h (div_pos (mul_pos h0 hQ) hv)
    rw [blockShape_smul ht.ne', norm_smul, Real.norm_of_nonneg ht.le, hC]
    field_simp

end Canon.ChainMail

end
