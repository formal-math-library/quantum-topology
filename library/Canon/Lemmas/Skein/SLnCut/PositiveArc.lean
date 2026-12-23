/-
The value of an arc turning back at a wall whose ends are in positive order.
-/
import Canon.Lemmas.Skein.SLnCut.ArcSwap
import Canon.Lemmas.Skein.SLnCut.CapRemoval
import Canon.Lemmas.Skein.HalfPlaneBall

/-!
# An arc turning back at a wall with positively ordered ends

An arc turning back whose ends are in positive order is isotopic to one in negative order with a
full turn of the framing.  A ball around a straight part of the latter shows that it is the
constant of a trivial arc divided by the constant of a twist, which is the inverse of a wall
constant.

## Main results

* `Skein.SLnSkein.wallConst_mul_rev_eq`: two conjugate wall constants give the constant of a twist.
* `Skein.WallTangle.IsBase.mk_plug_turn_pos`: the value of a positively ordered arc.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

/-- The product of the wall constants of conjugate states is the constant of a twist. -/
theorem SLnSkein.wallConst_mul_rev_eq {n : ℕ} {R : Type*} [CommRing R] (v : Rˣ) (i : Fin n) :
    ((SLnSkein.wallConst v i : R) * (SLnSkein.wallConst v (Fin.rev i) : R)) =
      (-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have h1 : m + 1 - 1 - i.val + (m + 1 - 1 - (Fin.rev i).val) = m := by
    rw [Fin.val_rev]
    omega
  have h2 : (m + 1) ^ 2 - 1 = m * (m + 2) := by
    rw [show (m + 1) ^ 2 = m * (m + 2) + 1 by ring]
    rfl
  simp only [SLnSkein.wallConst, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    SLnSkein.qParam]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, h1, h2, Nat.add_sub_cancel, neg_pow,
    ← pow_mul, ← pow_mul]
  ring

namespace WallTangle

open WebPicture

variable {d : Bool}

/-- The coordinates of the ball around a straight part of the exchanged arc; the first axis points
along the arc. -/
def twistPoint (d : Bool) (p : EuclideanSpace ℝ (Fin 3)) : ModelVec :=
  (!₂[exp (log (1 / 10) - arcDir d * p 0 / 10), -1 / 2 - arcDir d * p 1 / 10], -1 / 2 + p 2 / 10)

/-- The differential of `twistPoint` at `p`, applied to `w`. -/
def twistLinear (d : Bool) (p w : EuclideanSpace ℝ (Fin 3)) : ModelVec :=
  (!₂[exp (log (1 / 10) - arcDir d * p 0 / 10) * (-(arcDir d * w 0) / 10),
    -(arcDir d * w 1) / 10], w 2 / 10)

/-- The ball in the thickened half-plane. -/
def twistMap (d : Bool) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  modelPoint (twistPoint d p)

/-- The twisting map is smooth. -/
theorem contDiff_twistPoint : ContDiff ℝ ∞ (twistPoint d) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  refine ContDiff.prodMk ?_ (contDiff_const.add ((hc 2).div_const _))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_exp.comp (contDiff_const.sub ((contDiff_const.mul (hc 0)).div_const _))
  · exact contDiff_const.sub ((contDiff_const.mul (hc 1)).div_const _)

/-- The derivative of the twisting map is its linear part. -/
theorem fderiv_twistPoint (p w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (twistPoint d) p w = twistLinear d p w := by
  have hd := (contDiff_twistPoint (d := d)).differentiable (by simp) p
  have hc : ∀ i : Fin 3, HasDerivAt (fun r : ℝ => (p + r • w) i) (w i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (p i)
  have h0 : HasDerivAt (fun r : ℝ => twistPoint d (p + r • w)) (twistLinear d p w) 0 := by
    refine HasDerivAt.prodMk ?_ (((hc 2).div_const 10).const_add _)
    have h1 : HasDerivAt (fun r : ℝ => ![
        exp (log (1 / 10) - arcDir d * (p + r • w) 0 / 10),
        -1 / 2 - arcDir d * (p + r • w) 1 / 10])
        ![exp (log (1 / 10) - arcDir d * p 0 / 10) * (-(arcDir d * w 0) / 10),
          -(arcDir d * w 1) / 10] 0 := by
      refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · exact ((((hc 0).const_mul _).div_const 10).const_sub (log (1 / 10))).exp.congr_deriv
          (by simp [neg_div])
      · exact ((((hc 1).const_mul _).div_const 10).const_sub (-1 / 2 : ℝ)).congr_deriv
          (by simp [neg_div])
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 h1
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p) (by simp)
  simpa using h2.unique h0

/-- The twisting map stays off the wall. -/
theorem twistPoint_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (twistPoint d p).1 0 := exp_pos _

/-- The twisting map into the model is differentiable. -/
theorem mdifferentiable_twistMap : MDifferentiable (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (twistMap d) :=
  fun p => (((contMDiffOn_univ.1 (contMDiffOn_modelPoint_comp contDiff_twistPoint.contDiffOn
    fun p _ => (twistPoint_pos p).le)) p)).mdifferentiableAt (by simp)

/-- The differential of the coordinates of the ball in the thickened half-plane. -/
theorem mfderiv_twistPoint (p w : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (twistMap d) p w : ModelVec) =
      twistLinear d p w := by
  have hd := mdifferentiable_twistMap (d := d) p
  have h1 : writtenInExtChartAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p (twistMap d) = twistPoint d := by
    funext q
    simpa [writtenInExtChartAt, twistMap, extChartAt, chartAt, ChartedSpace.chartAt] using
      coe_modelPoint (twistPoint_pos q).le
  have h3 : (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (twistMap d) p :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ModelVec) = fderiv ℝ (twistPoint d) p := by
    rw [← fderivWithin_univ, ← h1]
    refine (hd.mfderiv).trans ?_
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id]
    rfl
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ModelVec => L w) h3).trans
    (fderiv_twistPoint p w)

/-- The radial coordinate stays within bounds. -/
theorem exp_bounds {z : ℝ} (hz : |z| ≤ 3) :
    1 / 100 < exp (log (1 / 10) - z / 10) ∧ exp (log (1 / 10) - z / 10) < 1 / 4 := by
  rw [sub_eq_add_neg, exp_add, exp_log (by norm_num)]
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h3 : 7 / 10 ≤ exp (-(z / 10)) := (by linarith : (7 / 10 : ℝ) ≤ -(z / 10) + 1).trans
    (add_one_le_exp _)
  have h4 : 7 / 10 ≤ exp (z / 10) := (by linarith : (7 / 10 : ℝ) ≤ z / 10 + 1).trans
    (add_one_le_exp _)
  have h5 : exp (z / 10) * exp (-(z / 10)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  constructor <;> nlinarith

/-- The direction of an arc keeps absolute values. -/
theorem abs_arcDir_mul (d : Bool) (z : ℝ) : |arcDir d * z| = |z| := by
  rcases arcDir_or d with h | h <;> simp [h]

/-- The standard ball goes into the box below depth three. -/
theorem twistPoint_mem_box {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    twistPoint d p ∈ box ∧ (twistPoint d p).1 0 < 3 := by
  obtain ⟨h1, h2⟩ := exp_bounds ((abs_arcDir_mul d (p 0)).trans_le (hp 0))
  refine ⟨⟨(exp_pos _).le, fun l => ?_, ?_⟩, lt_trans h2 (by norm_num)⟩
  · fin_cases l
    · show |exp _| ≤ 3
      rw [abs_of_pos (exp_pos _)]
      linarith
    · show |-1 / 2 - arcDir d * p 1 / 10| ≤ 3
      obtain ⟨a, b⟩ := abs_le.1 ((abs_arcDir_mul d (p 1)).trans_le (hp 1))
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · show |-1 / 2 + p 2 / 10| ≤ 3
    obtain ⟨a, b⟩ := abs_le.1 (hp 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The time at which the exchanged arc is at the depth `z` in the ball. -/
def twistTime (z : ℝ) : ℝ :=
  3 / 2 - exp (log (1 / 10) - z / 10)

/-- The time of a point lies in a short interval. -/
theorem twistTime_mem {z : ℝ} (hz : |z| ≤ 3) :
    twistTime z ∈ Ioo (5 / 4 : ℝ) (149 / 100) := by
  obtain ⟨h1, h2⟩ := exp_bounds hz
  simp only [twistTime, mem_Ioo]
  constructor <;> linarith

/-- The part of the full turn of the framing made up to the time `t` inside the ball. -/
def twistTurn (t : ℝ) : ℝ :=
  2 * π * smoothTransition
    ((10 * (log (1 / 10) - log (max (3 / 2 - t) (1 / 100))) + 1) / 2)

/-- The turn of the framing is continuous. -/
theorem continuous_twistTurn : Continuous twistTurn := by
  refine continuous_const.mul (smoothTransition.continuous.comp ?_)
  have hm : Continuous fun t : ℝ => log (max (3 / 2 - t) (1 / 100)) :=
    ((continuous_const.sub continuous_id).max continuous_const).log fun t =>
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  fun_prop

/-- The turn at the time of a point is a smooth step of a full turn. -/
theorem twistTurn_twistTime {z : ℝ} (hz : |z| ≤ 3) :
    twistTurn (twistTime z) = 2 * π * smoothTransition ((z + 1) / 2) := by
  rw [twistTurn, twistTime, sub_sub_cancel, max_eq_left (exp_bounds hz).1.le, log_exp]
  congr 3
  ring

/-- Outside the ball the turn is `0` or complete. -/
theorem twistTurn_of_notMem {t : ℝ} (ht : ∀ z, |z| ≤ 3 → t ≠ twistTime z) :
    twistTurn t = 0 ∨ twistTurn t = 2 * π := by
  set m := max (3 / 2 - t) (1 / 100)
  set z := 10 * (log (1 / 10) - log m) with hz
  rcases le_or_gt z (-1) with h | h
  · left
    rw [twistTurn, smoothTransition.zero_of_nonpos (by simp only [← hz, m]; linarith), mul_zero]
  rcases le_or_gt 1 z with h' | h'
  · right
    rw [twistTurn, smoothTransition.one_of_one_le (by simp only [← hz, m]; linarith), mul_one]
  exfalso
  have hz3 : |z| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hexp : exp (log (1 / 10) - z / 10) = m := by
    rw [hz, show log (1 / 10) - 10 * (log (1 / 10) - log m) / 10 = log m by ring,
      exp_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))]
  refine ht z hz3 ?_
  have hm : m ≠ 1 / 100 := fun hm => by
    have := (exp_bounds hz3).1
    rw [hexp, hm] at this
    exact lt_irrefl _ this
  have hm' : m = 3 / 2 - t := (max_choice (3 / 2 - t) (1 / 100)).resolve_right hm
  rw [twistTime, hexp, hm']
  ring

/-- The turn begins at zero. -/
theorem twistTurn_start : twistTurn (-3 / 2) = 0 := by
  rw [twistTurn, smoothTransition.zero_of_nonpos, mul_zero]
  rw [max_eq_left (by norm_num), ← log_div (by norm_num) (by norm_num)]
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 10 / (3 / 2 - -3 / 2) by norm_num)
  norm_num at h ⊢
  linarith

/-- The turn ends at a full turn. -/
theorem twistTurn_end : twistTurn (3 / 2) = 2 * π := by
  rw [twistTurn, smoothTransition.one_of_one_le, mul_one]
  rw [max_eq_right (by norm_num), ← log_div (by norm_num) (by norm_num)]
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 100 / (1 / 10) by norm_num)
  have h2 : log (1 / 10 / (1 / 100)) = -log (1 / 100 / (1 / 10)) := by
    rw [← log_inv]
    norm_num
  norm_num at h h2 ⊢
  linarith

/-- Beyond time one the turning arc moves straight. -/
theorem deriv_swap_of_gt {t : ℝ} (ht : 1 < t) :
    deriv turnX t = -1 ∧ deriv (turnY (-1 / 2) (1 / 2)) t = 0 := by
  constructor
  · have h : turnX =ᶠ[nhds t] fun r => 3 / 2 - r := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      rw [turnX, turnProfile_of_ge (le_of_lt hr)]
      ring
    rw [h.deriv_eq]
    exact ((hasDerivAt_id t).const_sub (3 / 2 : ℝ)).deriv
  · refine Filter.EventuallyEq.deriv_eq (f := fun _ => (1 / 2 : ℝ)) ?_ |>.trans (deriv_const _ _)
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [mem_Ioi] at hr
    rw [turnY, smoothTransition.one_of_one_le (by linarith)]
    norm_num

/-- The straight part of the arc is the image of the axis of the ball. -/
theorem swapPoint_twistTime {z : ℝ} (hz : |z| ≤ 3) :
    swapPoint 1 (twistTime (arcDir d * z)) = twistPoint d !₂[z, 0, 0] := by
  obtain ⟨h1, -⟩ := twistTime_mem ((abs_arcDir_mul d z).trans_le hz)
  have hY : turnY (-1 / 2) (1 / 2) (twistTime (arcDir d * z)) = 1 / 2 := by
    rw [turnY, smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hX : turnX (twistTime (arcDir d * z)) = exp (log (1 / 10) - arcDir d * z / 10) := by
    rw [turnX, turnProfile_of_ge (by linarith), twistTime]
    ring
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · simpa [swapPoint, twistPoint] using hX
    · show (1 - 2 * 1) * turnY (-1 / 2) (1 / 2) (twistTime (arcDir d * z)) =
          -1 / 2 - arcDir d * (0 : ℝ) / 10
      rw [hY]
      norm_num
  · show -turnY (-1 / 2) (1 / 2) (twistTime (arcDir d * z)) = -1 / 2 + (0 : ℝ) / 10
    rw [hY]
    norm_num

/-- The exchanged arc meets the ball only along its straight part. -/
theorem eq_of_swapPoint_eq {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (he : swapPoint 1 t = twistPoint d p) :
    p = !₂[p 0, 0, 0] ∧ t = twistTime (arcDir d * p 0) := by
  have hx : turnX t = exp (log (1 / 10) - arcDir d * p 0 / 10) :=
    congrArg (fun v : ModelVec => v.1 0) he
  have hy : (1 - 2 * 1) * turnY (-1 / 2) (1 / 2) t = -1 / 2 - arcDir d * p 1 / 10 :=
    congrArg (fun v : ModelVec => v.1 1) he
  have hh : -turnY (-1 / 2) (1 / 2) t = -1 / 2 + p 2 / 10 := congrArg Prod.snd he
  obtain ⟨-, h2⟩ := exp_bounds ((abs_arcDir_mul d (p 0)).trans_le (hp 0))
  obtain ⟨a, b⟩ := abs_le.1 (hp 2)
  have ht1 : 1 < t := by
    rcases le_or_gt t (-1) with h | h
    · rw [turnY, smoothTransition.zero_of_nonpos (by linarith)] at hh
      linarith
    · by_contra hlt
      obtain ⟨-, h4⟩ := turnProfile_mem ⟨h.le, not_lt.1 hlt⟩
      rw [turnX] at hx
      linarith
  have hY : turnY (-1 / 2) (1 / 2) t = 1 / 2 := by
    rw [turnY, smoothTransition.one_of_one_le (by linarith)]
    norm_num
  rw [hY] at hy hh
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp
    · simp
      rcases arcDir_or d with h | h <;> rw [h] at hy <;> linarith
    · simp
      linarith
  · rw [turnX, turnProfile_of_ge ht1.le] at hx
    rw [twistTime, ← hx]
    ring

/-- The linear part sends the axis to a multiple of the velocity. -/
theorem twistLinear_single (p : EuclideanSpace ℝ (Fin 3)) {z : ℝ} (hz : |z| ≤ 3)
    (hp : p 0 = z) :
    twistLinear d p (EuclideanSpace.single 0 1) =
      (arcDir d * (exp (log (1 / 10) - arcDir d * z / 10) / 10)) •
        swapVelocity 1 (twistTime (arcDir d * z)) := by
  obtain ⟨h1, h2⟩ := deriv_swap_of_gt
    (lt_trans (by norm_num) (twistTime_mem ((abs_arcDir_mul d z).trans_le hz)).1)
  subst hp
  simp only [twistLinear, swapVelocity, h1, h2]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp
    ring
  · simp

/-- The linear part sends a turned framing to a multiple of the framing on the side. -/
theorem twistLinear_framing (p : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 1 < t) {φ : ℝ → ℝ}
    {θ : ℝ} (hφ : sin (φ t) = -(arcDir d * sin θ) ∧ cos (φ t) = cos θ) :
    twistLinear d p (!₂[0, -sin θ, cos θ] : EuclideanSpace ℝ (Fin 3)) =
      (1 / 10 : ℝ) • sideFraming φ t := by
  obtain ⟨h1, h2⟩ := deriv_swap_of_gt ht
  simp only [twistLinear, sideFraming, h1, h2, hφ.1, hφ.2]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp
    ring
  · simp
    ring

variable {n : ℕ}

/-- The velocity of the framed arc is a multiple of that of the swap. -/
theorem curveVelocity_framedArc {side : Fin 0 → Bool} {line : Fin 0 → ℝ} {φ : ℝ → ℝ}
    {sA sB : Fin n}
    (hT : IsTangle side line (framedArc d (swapPoint 1) (sideFraming φ) sA sB))
    (q : Fin 0 ⊕ Fin 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    curveVelocity ((framedArc d (swapPoint 1) (sideFraming φ) sA sB).curve q) (Icc 0 1) τ =
      (3 * arcDir d) • swapVelocity 1 (arcDir d * (3 * τ - 3 / 2)) :=
  (curveVelocity_modelCurve (((hT.smooth q).differentiableOn (by simp)) τ hτ)
    (fun _ h => hT.zero_le q h) hτ).trans
    ((hasDerivAt_framedArc (hasDerivAt_swapPoint 1) d τ).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc one_pos τ hτ))

/-- The part of the exchanged arc in the ball is the picture of a strand along the first axis. -/
theorem frames_inter_twistBall {side : Fin 0 → Bool} {line : Fin 0 → ℝ} {φ θ : ℝ → ℝ}
    {sA sB : Fin n}
    (hT : IsTangle side line (framedArc d (swapPoint 1) (sideFraming φ) sA sB))
    (hφ : ∀ z, |z| ≤ 3 → sin (φ (twistTime (arcDir d * z))) = -(arcDir d * sin (θ z)) ∧
      cos (φ (twistTime (arcDir d * z))) = cos (θ z)) :
    frames (framedArc d (swapPoint 1) (sideFraming φ) sA sB) ∩
        pairsOver (twistMap d '' standardBall) =
      tangentPairMap (J := 𝓡 3) (twistMap d) ''
        (framedPoints (fun t => (⟨!₂[t, 0, 0], (!₂[0, -sin (θ t), cos (θ t)] :
          EuclideanSpace ℝ (Fin 3))⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) univ ∩
          pairsOver standardBall) := by
  set γ : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun t => ⟨!₂[t, 0, 0],
    (!₂[0, -sin (θ t), cos (θ t)] : EuclideanSpace ℝ (Fin 3))⟩
  have hvel : ∀ t, @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity γ univ t)
      (EuclideanSpace.single 0 1) := by
    intro t
    have h : HasDerivAt (fun t : ℝ => (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single 0 1) t := by
      have e : (fun t : ℝ => (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
          fun t => t • EuclideanSpace.single 0 1 := by
        funext r
        ext i
        fin_cases i <;> simp
      rw [e]
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      univ t (1 : ℝ) = _
    rw [mfderivWithin_univ, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  -- one point
  have hpt : ∀ z, |z| ≤ 3 → ∀ (w : EuclideanSpace ℝ (Fin 3)),
      (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (twistMap d)
        (!₂[z, 0, 0]) w : ModelVec) = twistLinear d !₂[z, 0, 0] w := fun z _ w =>
    mfderiv_twistPoint _ w
  have hX : ∀ z : ℝ, 0 < exp (log (1 / 10) - arcDir d * z / 10) / 10 := fun z => by positivity
  have hlin : ∀ (z : ℝ), |z| ≤ 3 → ∀ a b c : ℝ,
      twistLinear d !₂[z, 0, 0] (a • EuclideanSpace.single 0 1) =
          (a * (arcDir d * (exp (log (1 / 10) - arcDir d * z / 10) / 10))) •
            swapVelocity 1 (twistTime (arcDir d * z)) ∧
        twistLinear d !₂[z, 0, 0]
            (b • (!₂[0, -sin (θ z), cos (θ z)] : EuclideanSpace ℝ (Fin 3)) +
              c • EuclideanSpace.single 0 1) =
          (b / 10) • sideFraming φ (twistTime (arcDir d * z)) +
            (c * (arcDir d * (exp (log (1 / 10) - arcDir d * z / 10) / 10))) •
              swapVelocity 1 (twistTime (arcDir d * z)) := by
    intro z hz a b c
    rw [← fderiv_twistPoint, ← fderiv_twistPoint, map_smul, map_add, map_smul, map_smul,
      fderiv_twistPoint, fderiv_twistPoint, twistLinear_single _ hz (by simp),
      twistLinear_framing _
        (lt_trans (by norm_num) (twistTime_mem ((abs_arcDir_mul d z).trans_le hz)).1) (hφ z hz),
      smul_smul, smul_smul, smul_smul, mul_one_div]
    exact ⟨rfl, rfl⟩
  ext y
  constructor
  · rintro ⟨hy, p, hp, hpy⟩
    obtain ⟨q, τ, hτ, a, b, c, ha, hb, rfl⟩ := mem_iUnion.1 hy
    have he : swapPoint 1 (arcDir d * (3 * τ - 3 / 2)) = twistPoint d p :=
      modelPoint_injOn (hT.zero_le q hτ) (twistPoint_pos p).le hpy.symm
    obtain ⟨hp0, ht⟩ := eq_of_swapPoint_eq hp he
    set z := p 0
    have hz : |z| ≤ 3 := hp 0
    have hne := (hX z).ne'
    set X := exp (log (1 / 10) - arcDir d * z / 10) / 10
    refine ⟨⟨!₂[z, 0, 0], (3 * a / X) •
        curveVelocity γ univ z, (10 * b) • (γ z).2 + (3 * c / X) • curveVelocity γ univ z⟩,
      ⟨⟨z, mem_univ _, _, _, _, div_pos (by positivity) (hX z), by positivity, rfl⟩,
        hp0 ▸ hp⟩, ?_⟩
    refine tangentPair_ext ((congrArg (twistMap d) hp0.symm).trans hpy)
      ?_ ?_
    · refine (hpt z hz _).trans ?_
      show twistLinear d _ ((3 * a / X) • (show EuclideanSpace ℝ (Fin 3) from
        curveVelocity γ univ z)) = a • curveVelocity _ (Icc 0 1) τ
      rw [hvel, (hlin z hz _ 0 0).1, curveVelocity_framedArc hT q hτ, ht]
      refine Eq.trans ?_ (smul_smul a (3 * arcDir d) (swapVelocity 1 _)).symm
      congr 1
      rw [mul_comm (arcDir d), ← mul_assoc, div_mul_cancel₀ _ hne]
      ring
    · refine (hpt z hz _).trans ?_
      show twistLinear d _ ((10 * b) • (show EuclideanSpace ℝ (Fin 3) from (γ z).2) +
        (3 * c / X) • (show EuclideanSpace ℝ (Fin 3) from curveVelocity γ univ z)) = _
      rw [hvel]
      refine ((hlin z hz 0 _ _).2).trans ?_
      rw [curveVelocity_framedArc hT q hτ, ht, show 10 * b / 10 = b by ring]
      show _ = b • sideFraming φ (arcDir d * (3 * τ - 3 / 2)) +
        c • ((3 * arcDir d) • swapVelocity 1 (twistTime (arcDir d * z)))
      rw [ht, smul_smul]
      congr 2
      rw [mul_comm (arcDir d), ← mul_assoc, div_mul_cancel₀ _ hne]
      ring
  · rintro ⟨_, ⟨⟨z, -, a, b, c, ha, hb, rfl⟩, hzB⟩, rfl⟩
    have hz : |z| ≤ 3 := by simpa [γ] using hzB 0
    obtain ⟨h1, h2⟩ := twistTime_mem ((abs_arcDir_mul d z).trans_le hz)
    have hτ : (arcDir d * twistTime (arcDir d * z) + 3 / 2) / 3 ∈ Icc (0 : ℝ) 1 := by
      rcases arcDir_or d with h | h <;> rw [h] at h1 h2 ⊢ <;> constructor <;> linarith
    have ht : arcDir d * (3 * ((arcDir d * twistTime (arcDir d * z) + 3 / 2) / 3) - 3 / 2) =
        twistTime (arcDir d * z) := by
      rcases arcDir_or d with h | h <;> rw [h] <;> ring
    set X := exp (log (1 / 10) - arcDir d * z / 10) / 10
    refine ⟨mem_iUnion.2 ⟨.inr 0, _, hτ, a * X / 3, b / 10, c * X / 3,
      div_pos (mul_pos ha (hX z)) (by norm_num), by positivity, ?_⟩, _, hzB, rfl⟩
    refine tangentPair_ext ?_ ?_ ?_
    · show modelPoint (twistPoint d _) = modelPoint (swapPoint 1 _)
      rw [ht, swapPoint_twistTime hz]
    · refine (hpt z hz _).trans ?_
      show twistLinear d _ (a • (show EuclideanSpace ℝ (Fin 3) from curveVelocity γ univ z)) =
        (a * X / 3) • curveVelocity _ (Icc 0 1) _
      rw [hvel, (hlin z hz _ 0 0).1, curveVelocity_framedArc hT _ hτ, ht]
      exact ((smul_smul (a * X / 3) (3 * arcDir d) (swapVelocity 1 _)).trans
        (by congr 1; ring)).symm
    · refine (hpt z hz _).trans ?_
      show twistLinear d _ (b • (show EuclideanSpace ℝ (Fin 3) from (γ z).2) +
        c • (show EuclideanSpace ℝ (Fin 3) from curveVelocity γ univ z)) = _
      rw [hvel]
      refine ((hlin z hz 0 _ _).2).trans ?_
      rw [curveVelocity_framedArc hT _ hτ, ht]
      show _ = (b / 10) • sideFraming φ _ +
        (c * X / 3) • ((3 * arcDir d) • swapVelocity 1 (twistTime (arcDir d * z)))
      rw [ht, smul_smul]
      congr 2
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ line : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ} {sA sB : Fin n}

/-- The twisting map in the chart of the half plane. -/
theorem twistPoint_eq_halfPlaneChart (p : EuclideanSpace ℝ (Fin 3)) :
    (modelPoint (twistPoint d p)).1 = HalfPlaneBand.halfPlaneChart
      ((!₂[log (1 / 10), -1 / 2] : EuclideanSpace ℝ (Fin 2)) +
        (-(arcDir d / 10) : ℝ) • !₂[p 0, p 1]) := by
  refine Subtype.ext ?_
  rw [show (modelPoint (twistPoint d p)).1.1 = (twistPoint d p).1 from
    congrArg Prod.fst (coe_modelPoint (twistPoint_pos p).le)]
  ext i
  fin_cases i <;> simp [twistPoint, HalfPlaneBand.halfPlaneChart, HalfPlaneBand.pt_val,
    sub_eq_add_neg, (exp_pos _).le] <;> ring_nf

/-- The twisting map in an oriented chart is an oriented ball. -/
theorem isOrientedBall_twist (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    IsOrientedBall (thickenedOrientation o)
      fun p => Prod.map ψ f (modelPoint (twistPoint d p)) := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
    (!₂[log (1 / 10), -1 / 2] : EuclideanSpace ℝ (Fin 2)) + (-(arcDir d / 10) : ℝ) • q
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul _)
  have hAo : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) A := by
    intro q
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (D := (-(arcDir d / 10) : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ?_ ?_
    · rw [mfderiv_eq_fderiv]
      exact (((hasFDerivAt_id q).const_smul (-(arcDir d / 10) : ℝ)).const_add _).fderiv
    · show 0 < LinearMap.det ((-(arcDir d / 10) : ℝ) •
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
      rcases arcDir_or d with h | h <;> rw [h] <;> norm_num
  let χ : EuclideanSpace ℝ (Fin 2) → S := ψ ∘ HalfPlaneBand.halfPlaneChart ∘ A
  let g : ℝ → ℝ := fun r => f (-1 / 2 + r / 10)
  have hχ : ContMDiff (𝓡 2) I ∞ χ :=
    hψ.1.comp (HalfPlaneBand.contMDiff_halfPlaneChart.comp hA.contMDiff)
  have hχo : (Manifold.Orientation.euclidean 2).Preserves o χ := fun q =>
    Manifold.Orientation.PreservesAt.comp (g := ψ) (hψ.2.1 _)
      (Manifold.Orientation.PreservesAt.comp (g := HalfPlaneBand.halfPlaneChart)
        (HalfPlaneBand.preserves_halfPlaneChart _) (hAo q)
        ((HalfPlaneBand.contMDiff_halfPlaneChart _).mdifferentiableAt (by simp))
        (hA.contMDiff.mdifferentiableAt (by simp)))
      (hψ.1.mdifferentiableAt (by simp))
      ((HalfPlaneBand.contMDiff_halfPlaneChart.comp hA.contMDiff).mdifferentiableAt (by simp))
  have hdisc : ∀ q : EuclideanSpace ℝ (Fin 2), (∀ k, |q k| ≤ 3) →
      HalfPlaneBand.halfPlaneChart (A q) ∈ standardHalfDisc := by
    intro q hq l
    obtain ⟨-, h2⟩ := exp_bounds ((abs_arcDir_mul d (q 0)).trans_le (hq 0))
    obtain ⟨a, b⟩ := abs_le.1 ((abs_arcDir_mul d (q 1)).trans_le (hq 1))
    have hl : log (1 / 10) + -(arcDir d / 10) * q 0 =
        log (1 / 10) - arcDir d * q 0 / 10 := by ring
    fin_cases l <;> simp only [A, HalfPlaneBand.halfPlaneChart, HalfPlaneBand.pt_val]
    · show |max (exp (log (1 / 10) + -(arcDir d / 10) * q 0)) 0| ≤ 3
      rw [max_eq_left (exp_pos _).le, abs_of_pos (exp_pos _), hl]
      linarith
    · show |-1 / 2 + -(arcDir d / 10) * q 1| ≤ 3
      rw [abs_le]
      constructor <;> linarith
  have hball := isOrientedBall_surfaceChart hχ hχo fun q hq q' hq' h => by
    have h1 := hψ.2.2.1 (hdisc q hq) (hdisc q' hq') h
    have h2 := HalfPlaneBand.injective_halfPlaneChart h1
    rcases arcDir_or d with h | h <;> simpa [A, h] using h2
  have hgd : ∀ r, HasDerivAt g (deriv f (-1 / 2 + r / 10) * (1 / 10)) r := fun r =>
    ((hf.1.differentiable (by simp)) _).hasDerivAt.comp r
      (((hasDerivAt_id r).div_const (10 : ℝ)).const_add (-1 / 2))
  have hgs : ContDiff ℝ ∞ g := hf.1.comp (contDiff_const.add (contDiff_id.div_const _))
  have hg' : ∀ r, 0 < deriv g r := fun r => by
    rw [(hgd r).deriv]
    exact mul_pos (hf.2 _) (by norm_num)
  have e : (fun p => Prod.map ψ f (modelPoint (twistPoint d p))) =
      fun p : EuclideanSpace ℝ (Fin 3) => ((χ !₂[p 0, p 1]), g (p 2)) := by
    funext p
    exact Prod.ext (congrArg ψ (twistPoint_eq_halfPlaneChart p)) rfl
  rw [e]
  refine ⟨?_, fun p => ?_, ?_⟩
  · exact (contMDiff_fst.comp hball.1).prodMk
      (hgs.contMDiff.comp (contMDiff_snd.comp hball.1))
  · exact Height.preservesAt_prodMap_id_comp o _ (fun r => (hgd r).differentiableAt) hg'
      (hball.2.1 p) (hball.1.mdifferentiableAt (by simp))
  · intro p hp q hq h
    refine hball.2.2 hp hq (Prod.ext (congrArg Prod.fst h :) ?_)
    exact ((strictMono_of_deriv_pos hg').injective (congrArg Prod.snd h) :)

/-- The two webs of a twist on the straight part of the exchanged arc. -/
theorem IsBase.isBallMove_twist (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n)
    (hT₀ : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (sideFraming fun t => swapAngle t - twistTurn t) sA sB))
    (hT₁ : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (sideFraming swapAngle) sA sB)) :
    FramedWeb.IsBallMove o ![hbase.plug s hT₀, hbase.plug s hT₁] ![twist, straight]
      fun _ => ∅ := by
  set M : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ := twistMap d
  set Φ := Prod.map ψ f
  have hM : MDifferentiable (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M := mdifferentiable_twistMap
  have hchain : ∀ Q : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Φ ∘ M) '' Q =
        tangentPairMap Φ '' (tangentPairMap M '' Q) := fun Q => by
    rw [image_image]
    refine image_congr fun x _ => tangentPair_ext rfl ?_ ?_ <;>
    · rw [mfderiv_comp _ ((contMDiff_wallChart hbase.halfDisc hbase.height).mdifferentiableAt
        (by simp)) (hM _)]
      rfl
  have hout : ∀ p ∈ standardBall, Φ (M p) ∉ outerPoints c e loc δ := fun p hp h =>
    (twistPoint_mem_box hp).2.ne (hbase.eq_three_of_mem_outerPoints hT₀ (twistPoint_mem_box hp).1 h)
  have hinside : ∀ {φ : ℝ → ℝ}
      (hT : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ) sA sB)),
      ∀ y ∈ frames (framedArc d (swapPoint 1) (sideFraming φ) sA sB), ∀ p ∈ standardBall,
        Φ y.1 = Φ (M p) → y.1 ∈ M '' standardBall := by
    intro φ hT y hy p hp he
    obtain ⟨q, τ, hτ, a, b, g, -, -, rfl⟩ := mem_iUnion.1 hy
    refine ⟨p, hp, congrArg modelPoint ?_⟩
    rcases q with i | q
    · exact i.elim0
    exact (wallChart_injOn hbase.halfDisc hbase.height (hT.mem_box_inr q τ hτ)
      (twistPoint_mem_box hp).1 he).symm
  have hpic : ∀ {φ θ : ℝ → ℝ}
      (hT : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ) sA sB))
      (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))),
      A = framedPoints (fun t => (⟨!₂[t, 0, 0], (!₂[0, -sin (θ t), cos (θ t)] :
          EuclideanSpace ℝ (Fin 3))⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) univ →
      (∀ z, |z| ≤ 3 → sin (φ (twistTime (arcDir d * z))) = -(arcDir d * sin (θ z)) ∧
        cos (φ (twistTime (arcDir d * z))) = cos (θ z)) →
      (hbase.plug s hT).HasPicture (Φ ∘ M) standardBall A ∅ fun _ => ∅ := by
    intro φ θ hT A hA hφ
    subst hA
    refine ⟨?_, ?_, fun l => ?_⟩
    · rw [hchain, ← frames_inter_twistBall hT hφ]
      simp only [IsBase.plug, hbase.webFrames_plug hT]
      ext x
      constructor
      · rintro ⟨hx | ⟨y, hy, rfl⟩, p, hp, he⟩
        · refine absurd ?_ (hout p hp)
          rw [show Φ (M p) = x.1 from he]
          exact fst_mem_outerPoints hx
        · exact ⟨y, ⟨hy, hinside hT y hy p hp he.symm⟩, rfl⟩
      · rintro ⟨y, ⟨hy, p, hp, he⟩, rfl⟩
        exact ⟨.inr ⟨y, hy, rfl⟩, p, hp, congrArg Φ he⟩
    · simp only [IsBase.plug, hbase.webVertices_plug hT, empty_inter, image_empty]
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨hx | ⟨y, ⟨z, -, hpos, -⟩, -⟩, p, hp, rfl⟩
      · obtain ⟨-, y, hy, he⟩ := hx
        refine hout p hp ?_
        rw [show Φ (M p) = (endFrame e y).proj from he.symm]
        exact hbase.endFrame_mem_outerPoints hy
      · obtain ⟨q, b⟩ := z
        simp only [Data.endPos, framedArc, time_endTime] at hpos
        cases b <;> cases d <;> simp [swapPoint, turnX_start, turnX_end] at hpos
    · simp only [IsBase.plug, hbase.webStates_plug hT, empty_inter, image_empty]
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨hx | ⟨_, ⟨z, hz, h0, rfl, -⟩, he⟩, p, hp, hx'⟩
      · obtain ⟨-, y, hy, he, -⟩ := hx
        refine hout p hp ?_
        rw [show Φ (M p) = (endFrame e y).proj from hx'.trans he.symm]
        exact hbase.endFrame_mem_outerPoints hy
      · have h := wallChart_injOn hbase.halfDisc hbase.height
          (pos_mem_box hT (isCore_endTime hz)) (twistPoint_mem_box hp).1 (he.trans hx'.symm)
        exact (twistPoint_pos p).ne' ((congrArg (fun v : ModelVec => v.1 0) h).symm.trans h0)
  have hoff : ∀ (τ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p ∈ standardBall →
      swapPoint 1 (arcDir d * (3 * τ - 3 / 2)) ≠ twistPoint d p →
      τ ∈ Icc (0 : ℝ) 1 → Φ (modelPoint (swapPoint 1 (arcDir d * (3 * τ - 3 / 2)))) ≠ Φ (M p) :=
    fun τ p hp hne hτ he => hne (wallChart_injOn hbase.halfDisc hbase.height
      (swapPoint_mem_box ⟨zero_le_one, le_rfl⟩ (time_mem d hτ)) (twistPoint_mem_box hp).1 he)
  have hvel : ∀ {φ : ℝ → ℝ}
      (hT : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ) sA sB))
      {φ' : ℝ → ℝ}
      (hT' : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ') sA sB)),
      (∀ t, (∀ z, |z| ≤ 3 → t ≠ twistTime z) → sideFraming φ t = sideFraming φ' t) →
      (hbase.plug s hT).frames \ pairsOver (Φ ∘ M '' standardBall) ⊆
        (hbase.plug s hT').frames := by
    intro φ hT φ' hT' hsame x hx
    simp only [IsBase.plug, hbase.webFrames_plug hT] at hx
    simp only [IsBase.plug, hbase.webFrames_plug hT']
    obtain ⟨hx | ⟨y, hy, rfl⟩, hxB⟩ := hx
    · exact .inl hx
    obtain ⟨q, τ, hτ, a, b, g, ha, hb, rfl⟩ := mem_iUnion.1 hy
    have ht : ∀ z, |z| ≤ 3 → arcDir d * (3 * τ - 3 / 2) ≠ twistTime z := by
      intro z hz he
      have hz' : |arcDir d * z| ≤ 3 := (abs_arcDir_mul d z).trans_le hz
      refine hxB ⟨!₂[arcDir d * z, 0, 0], fun k => ?_, ?_⟩
      · fin_cases k <;> simp
        exact (abs_mul _ _).symm.trans_le hz'
      · show Φ (modelPoint (twistPoint d _)) =
          Φ (modelPoint (swapPoint 1 (arcDir d * (3 * τ - 3 / 2))))
        rw [he, ← swapPoint_twistTime hz', ← mul_assoc, arcDir_sq, one_mul]
    refine .inr ⟨_, mem_iUnion.2 ⟨q, τ, hτ, a, b, g, ha, hb, ?_⟩, rfl⟩
    refine tangentPair_ext rfl ?_ ?_
    · rw [curveVelocity_framedArc hT q hτ, curveVelocity_framedArc hT' q hτ]
      rfl
    · rw [curveVelocity_framedArc hT q hτ, curveVelocity_framedArc hT' q hτ]
      show b • sideFraming φ (arcDir d * (3 * τ - 3 / 2)) + _ =
        b • sideFraming φ' (arcDir d * (3 * τ - 3 / 2)) + _
      rw [hsame _ ht]
      rfl
  have hsame : ∀ t, (∀ z, |z| ≤ 3 → t ≠ twistTime z) →
      sideFraming (fun t => swapAngle t - twistTurn t) t = sideFraming swapAngle t := by
    intro t ht
    rcases twistTurn_of_notMem ht with h | h <;>
      simp [sideFraming, h, sin_sub_two_pi, cos_sub_two_pi]
  have hagree : FramedWeb.AgreeOutside (Φ ∘ M '' standardBall) (hbase.plug s hT₀)
      (hbase.plug s hT₁) := by
    refine ⟨subset_antisymm (fun x hx => ⟨hvel hT₀ hT₁ hsame hx, hx.2⟩)
      (fun x hx => ⟨hvel hT₁ hT₀ (fun t h => (hsame t h).symm) hx, hx.2⟩), ?_, fun l => ?_⟩ <;>
      simp only [IsBase.plug, hbase.webVertices_plug hT₀, hbase.webVertices_plug hT₁,
        hbase.webStates_plug hT₀, hbase.webStates_plug hT₁] <;> rfl
  refine ⟨Φ ∘ M, isOrientedBall_twist hbase.halfDisc hbase.height,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨⟨rfl, rfl, fun _ => rfl⟩, hagree⟩, Fin.forall_fin_two.2
      ⟨⟨hagree.1.symm, hagree.2.1.symm, fun k => (hagree.2.2 k).symm⟩, ⟨rfl, rfl, fun _ => rfl⟩⟩⟩⟩
  · refine hpic hT₀ twist (θ := fun t => 2 * π * smoothTransition ((t + 1) / 2)) rfl fun z hz => ?_
    have hz' : |arcDir d * z| ≤ 3 := (abs_arcDir_mul d z).trans_le hz
    have h1 : swapAngle (twistTime (arcDir d * z)) = 2 * π := by
      rw [swapAngle, smoothTransition.one_of_one_le (by linarith [(twistTime_mem hz').1]), mul_one]
    rw [h1, twistTurn_twistTime hz', sin_two_pi_sub, cos_two_pi_sub]
    rcases arcDir_or d with h | h <;> rw [h]
    · simp
    · rw [show (-1 * z + 1) / 2 = 1 - (z + 1) / 2 by ring, smoothTransition_one_sub,
        show 2 * π * (1 - smoothTransition ((z + 1) / 2)) =
          2 * π - 2 * π * smoothTransition ((z + 1) / 2) by ring, sin_two_pi_sub, cos_two_pi_sub]
      simp
  · refine hpic hT₁ straight (θ := fun _ => 0) ?_ fun z hz => ?_
    · refine congrArg (framedPoints · univ) (funext fun t => ?_)
      have h1 : (!₂[t, 0 + (0 - 0) * smoothTransition ((t + 1) / 2), 0 * hill t] :
          EuclideanSpace ℝ (Fin 3)) = !₂[t, 0, 0] := by simp
      have h2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
          (!₂[0, -sin 0, cos 0] : EuclideanSpace ℝ (Fin 3)) := by
        ext i
        fin_cases i <;> simp
      show (⟨(!₂[t, 0 + (0 - 0) * smoothTransition ((t + 1) / 2), 0 * hill t] :
          EuclideanSpace ℝ (Fin 3)),
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = _
      rw [h1, h2]
    · have h1 : swapAngle (twistTime (arcDir d * z)) = 2 * π := by
        rw [swapAngle, smoothTransition.one_of_one_le
          (by linarith [(twistTime_mem ((abs_arcDir_mul d z).trans_le hz)).1]), mul_one]
      simp [h1]

/-- **An arc turning back with positively ordered ends**, directed from its higher end if `d` and
to it otherwise, is the inverse of the wall constant of the state `sA` of its higher end when the
states are conjugate, and zero otherwise. -/
theorem IsBase.mk_plug_turn_pos (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {h : Fin 0 → ℝ} {st : Fin 0 → Fin n}
    (hT : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h (bif d then -1 / 2 else 1 / 2)
        (bif d then 1 / 2 else -1 / 2) (bif d then 1 / 2 else -1 / 2)
        (bif d then -1 / 2 else 1 / 2) st (bif d then sA else sB) (bif d then sB else sA)))
    (hL : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line line h st)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) =
      (if sB = Fin.rev sA then (((SLnSkein.wallConst v sA)⁻¹ : Rˣ) : R) else 0) •
        StatedSLnSkein.mk o R v (hbase.plug s hL) := by
  have hN : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h (bif d then 1 / 2 else -1 / 2)
        (bif d then -1 / 2 else 1 / 2) (bif d then 1 / 2 else -1 / 2)
        (bif d then -1 / 2 else 1 / 2) st (bif d then sA else sB) (bif d then sB else sA)) :=
    isTangle_turn (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (by cases d <;> norm_num) (by cases d <;> norm_num) (by cases d <;> norm_num)
      (by cases d <;> norm_num) (by cases d <;> norm_num) (fun i => i.elim0) (by
        intro i j hij
        induction i using Fin.addCases with
        | left i => exact i.elim0
        | right i => induction j using Fin.addCases with
          | left j => exact j.elim0
          | right j =>
            rw [Fin.append_right, Fin.append_right] at hij
            fin_cases i <;> fin_cases j <;> first | rfl | (cases d <;> norm_num at hij))
  have hneg : StatedSLnSkein.mk o R v (hbase.plug s hN) =
      capWeight v sB sA • StatedSLnSkein.mk o R v (hbase.plug s hL) := by
    rw [hbase.mk_plug_turn_neg (R := R) (v := v) s (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (by cases d <;> norm_num)
      (by cases d <;> norm_num) (by cases d <;> norm_num) (by cases d <;> norm_num)
      (by cases d <;> norm_num) (by cases d <;> norm_num) (by cases d <;> norm_num)
      (fun i => i.elim0) (fun i => i.elim0) hN hL]
    cases d <;> norm_num
  have hTP : IsTangle (fun i => (loc i).2) line (framedArc d
      (turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)) (fun _ => (0, 1)) sA sB) :=
    turnTangle_eq_framedArc _ _ _ _ _ _ _ st sA sB ▸ hT
  have hTN : IsTangle (fun i => (loc i).2) line (framedArc d
      (turnPoint (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)) (fun _ => (0, 1)) sA sB) :=
    turnTangle_eq_framedArc _ _ _ _ _ _ _ st sA sB ▸ hN
  have eP : hbase.plug s hT = hbase.plug s hTP := by
    congr 1
    exact turnTangle_eq_framedArc _ _ _ _ _ _ _ st sA sB
  have eN : hbase.plug s hN = hbase.plug s hTN := by
    congr 1
    exact turnTangle_eq_framedArc _ _ _ _ _ _ _ st sA sB
  have hφ₀ : Continuous fun t => swapAngle t - twistTurn t :=
    continuous_swapAngle.sub continuous_twistTurn
  have hA₀ : swapAngle (-3 / 2) - twistTurn (-3 / 2) = 0 := by
    rw [swapAngle_start, twistTurn_start, sub_zero]
  have hB₀ : swapAngle (3 / 2) - twistTurn (3 / 2) = 0 := by
    rw [swapAngle_end, twistTurn_end, sub_self]
  have hT₀ : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1)
      (sideFraming fun t => swapAngle t - twistTurn t) sA sB) :=
    isTangle_sideFraming hφ₀ (.inl hA₀) (.inl hB₀)
  have hT₁ : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (sideFraming swapAngle) sA sB) :=
    isTangle_sideFraming continuous_swapAngle (.inl swapAngle_start) (.inr swapAngle_end)
  have hTz : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (fun _ => (0, 1)) sA sB) :=
    sideFraming_zero ▸ isTangle_sideFraming continuous_const (.inl rfl) (.inl rfl)
  have hTz' : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (sideFraming fun _ => 0) sA sB) :=
    sideFraming_zero.symm ▸ hTz
  have htw := StatedSLnSkein.mk_twist (R := R) (v := v) (hbase.isBallMove_twist s hT₀ hT₁)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htw
  have e0 := hbase.mk_plug_sideFraming_congr (R := R) (v := v) s hφ₀ (φ' := fun _ => 0)
    continuous_const (.inl hA₀) (.inl hB₀) hA₀.symm hB₀.symm hT₀ hTz'
  have ez : hbase.plug s hTz' = hbase.plug s hTz := by
    congr 1
    rw [sideFraming_zero]
  rw [e0, ez, hbase.mk_plug_swapped_up s hTz hTN, ← eN, hneg,
    ← hbase.mk_plug_swap s hTP hT₁, ← eP, ← SLnSkein.wallConst_mul_rev_eq v sA] at htw
  -- divide by the constant of the twist
  set u := (SLnSkein.wallConst v sA)⁻¹ * (SLnSkein.wallConst v sA.rev)⁻¹
  have hu : (u : R) * ((SLnSkein.wallConst v sA : R) * (SLnSkein.wallConst v sA.rev : R)) = 1 := by
    rw [Units.val_mul, mul_mul_mul_comm, Units.inv_mul, Units.inv_mul, one_mul]
  have h := congrArg (fun x => (u : R) • x) htw
  simp only [smul_smul, hu, one_smul] at h
  rw [← h, capWeight]
  by_cases hc : sB = Fin.rev sA
  · subst hc
    rw [if_pos rfl, if_pos rfl, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · rw [if_neg hc, if_neg hc, mul_zero]

end WallTangle

end Skein
