/-
The plans of the two cells of the curl of the corner model: smoothness and derivatives.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlLevel
import Canon.Lemmas.Skein.SmoothAbsSlope

/-!
# The plans of the two cells of the curl: smoothness and derivatives

The plan `Skein.KCF.cornerPlan v v' ε lam Ω P` of a cell around a corner
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel`) sends `(X, Y)` to the point `A v + B v'` of
the level `A + B - ε * smoothAbs ((B - A) / ε) = -2 * Ω Y` at the place
`B - A = lam * X + turnStep (X / 2) * P Y`.  This file computes its two partial derivatives.
With `σ` the slope of the rounded absolute value at the place, `τ = turnStep (X / 2)`,
`2 μ` the slope of the place along the level and `2 ν` the slope of `Ω`, the derivative along
the levels is `μ ((σ - 1) v + (σ + 1) v')` and, where the spread `P` has the slope of `Ω`, the
derivative across them is `-ν ((2 + (1 - σ) τ) v + (2 - (1 + σ) τ) v')`.  The Jacobian
determinant is `4 μ ν` times that of `(v, v')`.

## Main statements

* `Skein.KCF.contDiff_cornerPlan`, `Skein.KCF.hasDerivAt_cornerPlan_fst`,
  `Skein.KCF.hasDerivAt_cornerPlan_snd`, `Skein.KCF.cornerPlan_det`,
  `Skein.KCF.exists_cornerPlan_fderiv`: the plan of a cell around a corner.
* `Skein.KCF.cornerPlan_of_le`, `Skein.KCF.cornerPlan_of_ge`: its two collars, where it is
  affine along the levels.
* `Skein.KCF.contDiff_curlPlanOne`, `Skein.KCF.curlPlanOne_fderiv`,
  `Skein.KCF.curlPlanOne_det_pos`, `Skein.KCF.curlPlanOne_of_le`, `Skein.KCF.curlPlanOne_of_ge`
  and the same for `Skein.KCF.curlPlanTwo`: the plans of the two cells of the curl of the corner
  model.
* `Skein.KCF.contDiff_curlHeight`, `Skein.KCF.fderiv_curlHeight_pos`: their height.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The plan of a cell around a corner -/

section Generic

variable {ε lam : ℝ} {Ω P : ℝ → ℝ}

/-- The function `turnStep` is smooth. -/
private theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep := by
  unfold turnStep
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

/-- The plan of a cell around a corner is smooth. -/
theorem contDiff_cornerPlan (v v' : ℝ × ℝ) (ε lam : ℝ) (hΩ : ContDiff ℝ ∞ Ω)
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (cornerPlan v v' ε lam Ω P) := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => lam * q.1 + turnStep (q.1 / 2) * P q.2 :=
    (contDiff_const.mul contDiff_fst).add
      ((contDiff_turnStep.comp (contDiff_fst.div_const 2)).mul (hP.comp contDiff_snd))
  have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ε * smoothAbs ((lam * q.1 + turnStep (q.1 / 2) * P q.2) / ε) :=
    contDiff_const.mul (contDiff_smoothAbs.comp (hu.div_const ε))
  have hΩ' : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Ω q.2 := contDiff_const.mul (hΩ.comp contDiff_snd)
  have hA := ((hS.sub hΩ').sub hu).div_const 2
  have hB := ((hS.sub hΩ').add hu).div_const 2
  exact ((hA.mul contDiff_const).add (hB.mul contDiff_const)).prodMk
    ((hA.mul contDiff_const).add (hB.mul contDiff_const))

/-- The derivative of the plan of a cell around a corner along its levels. -/
theorem hasDerivAt_cornerPlan_fst (v v' : ℝ × ℝ) (hε : ε ≠ 0) (lam : ℝ) (Ω P : ℝ → ℝ)
    (X Y : ℝ) :
    HasDerivAt (fun x => cornerPlan v v' ε lam Ω P (x, Y))
      ((lam + deriv turnStep (X / 2) / 2 * P Y) / 2 *
            (deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε) - 1) * v.1 +
          (lam + deriv turnStep (X / 2) / 2 * P Y) / 2 *
            (deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε) + 1) * v'.1,
        (lam + deriv turnStep (X / 2) / 2 * P Y) / 2 *
            (deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε) - 1) * v.2 +
          (lam + deriv turnStep (X / 2) / 2 * P Y) / 2 *
            (deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε) + 1) * v'.2) X := by
  have ht := HasDerivAt.comp X (hasDerivAt_turnStep (X / 2)).1 ((hasDerivAt_id' X).div_const 2)
  have hu : HasDerivAt (fun x : ℝ => lam * x + turnStep (x / 2) * P Y)
      (lam * 1 + deriv turnStep (X / 2) * (1 / 2) * P Y) X :=
    ((hasDerivAt_id' X).const_mul lam).add (ht.mul_const (P Y))
  have hs : HasDerivAt smoothAbs (deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε))
      ((lam * X + turnStep (X / 2) * P Y) / ε) :=
    (contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt
  have hS := (hs.comp X (hu.div_const ε)).const_mul ε
  have hA := (((hS.sub_const (2 * Ω Y)).sub hu).div_const 2)
  have hB := (((hS.sub_const (2 * Ω Y)).add hu).div_const 2)
  have h1 := (hA.mul_const v.1).add (hB.mul_const v'.1)
  have h2 := (hA.mul_const v.2).add (hB.mul_const v'.2)
  have h : HasDerivAt (fun x => cornerPlan v v' ε lam Ω P (x, Y)) _ X := h1.prodMk h2
  convert h using 1
  refine Prod.ext ?_ ?_ <;> · simp only; field_simp

/-- The derivative of the plan of a cell around a corner across its levels. -/
theorem hasDerivAt_cornerPlan_snd (v v' : ℝ × ℝ) (hε : ε ≠ 0) (lam : ℝ) {Ω' P' : ℝ} (X : ℝ)
    {Y : ℝ} (hΩ : HasDerivAt Ω Ω' Y) (hP : HasDerivAt P P' Y) :
    HasDerivAt (fun y => cornerPlan v v' ε lam Ω P (X, y))
      ((-Ω' - (1 - deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε)) *
              turnStep (X / 2) * P' / 2) * v.1 +
          (-Ω' + (1 + deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε)) *
              turnStep (X / 2) * P' / 2) * v'.1,
        (-Ω' - (1 - deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε)) *
              turnStep (X / 2) * P' / 2) * v.2 +
          (-Ω' + (1 + deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε)) *
              turnStep (X / 2) * P' / 2) * v'.2) Y := by
  have hu : HasDerivAt (fun y : ℝ => lam * X + turnStep (X / 2) * P y)
      (turnStep (X / 2) * P') Y := (hP.const_mul (turnStep (X / 2))).const_add (lam * X)
  have hs : HasDerivAt smoothAbs (deriv smoothAbs ((lam * X + turnStep (X / 2) * P Y) / ε))
      ((lam * X + turnStep (X / 2) * P Y) / ε) :=
    (contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt
  have hS := (hs.comp Y (hu.div_const ε)).const_mul ε
  have hA := (((hS.sub (hΩ.const_mul 2)).sub hu).div_const 2)
  have hB := (((hS.sub (hΩ.const_mul 2)).add hu).div_const 2)
  have h1 := (hA.mul_const v.1).add (hB.mul_const v'.1)
  have h2 := (hA.mul_const v.2).add (hB.mul_const v'.2)
  have h : HasDerivAt (fun y => cornerPlan v v' ε lam Ω P (X, y)) _ Y := h1.prodMk h2
  convert h using 1
  refine Prod.ext ?_ ?_ <;> · simp only; field_simp; ring

/-- The derivative of a map of the plane in the first direction is the derivative of its
restriction to a horizontal line. -/
private theorem fderiv_fst_eq {R : ℝ × ℝ → ℝ × ℝ} {q d : ℝ × ℝ} (hR : DifferentiableAt ℝ R q)
    (h : HasDerivAt (fun x => R (x, q.2)) d q.1) : fderiv ℝ R q (1, 0) = d := by
  have h1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hR.hasFDerivAt.comp_hasDerivAt q.1 h1).unique h

/-- The derivative of a map of the plane in the second direction is the derivative of its
restriction to a vertical line. -/
private theorem fderiv_snd_eq {R : ℝ × ℝ → ℝ × ℝ} {q d : ℝ × ℝ} (hR : DifferentiableAt ℝ R q)
    (h : HasDerivAt (fun y => R (q.1, y)) d q.2) : fderiv ℝ R q (0, 1) = d := by
  have h1 : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
  exact (hR.hasFDerivAt.comp_hasDerivAt q.2 h1).unique h

end Generic

/-! ### The turning function and the slope of the rounded absolute value -/

/-- The turning function is more than `-1` after `-1`. -/
theorem neg_one_lt_turnStep {T : ℝ} (h : -1 < T) : -1 < turnStep T := by
  have := Real.smoothTransition.pos_of_pos (show 0 < (T + 1) / 2 by linarith)
  rw [turnStep]
  linarith

/-- The turning function is less than `1` before `1`. -/
theorem turnStep_lt_one {T : ℝ} (h : T < 1) : turnStep T < 1 := by
  have := Real.smoothTransition.lt_one_of_lt_one (show (T + 1) / 2 < 1 by linarith)
  rw [turnStep]
  linarith

/-- The turning function takes its values in `[-1, 1]`. -/
theorem abs_turnStep_le (T : ℝ) : |turnStep T| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((T + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((T + 1) / 2)
  rw [turnStep, abs_le]
  constructor <;> linarith

/-- The slope of the rounded absolute value is `1` after `3/2`. -/
theorem deriv_smoothAbs_of_three_halves_lt {w : ℝ} (h : 3 / 2 < w) : deriv smoothAbs w = 1 := by
  have he : smoothAbs =ᶠ[𝓝 w] fun w => w := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    have hx' : (3 / 2 : ℝ) < x := hx
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos (by linarith)]; exact hx'.le),
      abs_of_pos (by linarith)]
  rw [he.deriv_eq]
  exact (hasDerivAt_id' w).deriv

/-- The slope of the rounded absolute value is `-1` before `-(3/2)`. -/
theorem deriv_smoothAbs_of_lt_neg_three_halves {w : ℝ} (h : w < -(3 / 2)) :
    deriv smoothAbs w = -1 := by
  have he : smoothAbs =ᶠ[𝓝 w] fun w => -w := by
    filter_upwards [Iio_mem_nhds h] with x hx
    have hx' : x < -(3 / 2 : ℝ) := hx
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
  rw [he.deriv_eq]
  exact (hasDerivAt_neg' w).deriv

/-! ### The two collars of the plan of a cell around a corner -/

section Collars

variable {ε lam : ℝ} {Ω P : ℝ → ℝ}

/-- Before `-2` the plan of a cell around a corner is affine along its levels: the entry
collar. -/
theorem cornerPlan_of_le (v v' : ℝ × ℝ) (hε : 0 < ε) (hlam : ε ≤ lam) {X Y : ℝ} (hX : X ≤ -2)
    (hP : 0 ≤ P Y) :
    cornerPlan v v' ε lam Ω P (X, Y) =
      ((P Y - lam * X - Ω Y) * v.1 + -Ω Y * v'.1, (P Y - lam * X - Ω Y) * v.2 + -Ω Y * v'.2) := by
  have ht : turnStep (X / 2) = -1 := turnStep_of_le_neg_one (by linarith)
  have hu : (lam * X + -1 * P Y) / ε ≤ -2 := by
    rw [div_le_iff₀ hε]
    nlinarith
  have hS : ε * smoothAbs ((lam * X + -1 * P Y) / ε) = -(lam * X + -1 * P Y) := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
    field_simp
  simp only [cornerPlan, ht, hS]
  refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- After `2` the plan of a cell around a corner is affine along its levels: the exit
collar. -/
theorem cornerPlan_of_ge (v v' : ℝ × ℝ) (hε : 0 < ε) (hlam : ε ≤ lam) {X Y : ℝ} (hX : 2 ≤ X)
    (hP : 0 ≤ P Y) :
    cornerPlan v v' ε lam Ω P (X, Y) =
      (-Ω Y * v.1 + (lam * X + P Y - Ω Y) * v'.1, -Ω Y * v.2 + (lam * X + P Y - Ω Y) * v'.2) := by
  have ht : turnStep (X / 2) = 1 := turnStep_of_one_le (by linarith)
  have hu : 2 ≤ (lam * X + 1 * P Y) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hS : ε * smoothAbs ((lam * X + 1 * P Y) / ε) = lam * X + 1 * P Y := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by linarith)]
    field_simp
  simp only [cornerPlan, ht, hS]
  refine Prod.ext ?_ ?_ <;> · simp only; ring

end Collars

/-! ### The derivative of the plan of a cell around a corner -/

section Derivative

variable {ε lam : ℝ} {Ω P : ℝ → ℝ}

/-- The Jacobian determinant of the plan of a cell around a corner. -/
theorem cornerPlan_det (v v' : ℝ × ℝ) (hε : ε ≠ 0) (lam : ℝ) (hΩ : ContDiff ℝ ∞ Ω)
    (hP : ContDiff ℝ ∞ P) (q : ℝ × ℝ) :
    (fderiv ℝ (cornerPlan v v' ε lam Ω P) q (1, 0)).1 *
          (fderiv ℝ (cornerPlan v v' ε lam Ω P) q (0, 1)).2 -
        (fderiv ℝ (cornerPlan v v' ε lam Ω P) q (1, 0)).2 *
          (fderiv ℝ (cornerPlan v v' ε lam Ω P) q (0, 1)).1 =
      (lam + deriv turnStep (q.1 / 2) / 2 * P q.2) * deriv Ω q.2 *
        (v.1 * v'.2 - v.2 * v'.1) := by
  have hR : DifferentiableAt ℝ (cornerPlan v v' ε lam Ω P) q :=
    (contDiff_cornerPlan v v' ε lam hΩ hP).differentiable (by simp) q
  rw [fderiv_fst_eq hR (hasDerivAt_cornerPlan_fst v v' hε lam Ω P q.1 q.2),
    fderiv_snd_eq hR (hasDerivAt_cornerPlan_snd v v' hε lam q.1
      (hΩ.differentiable (by simp) q.2).hasDerivAt (hP.differentiable (by simp) q.2).hasDerivAt)]
  ring

/-- **The derivative of the plan of a cell around a corner, in normal form**, at a point where
the spread and the level have the same slope: along the levels it is
`μ ((σ - 1) v + (σ + 1) v')`, across them `-ν ((2 + (1 - σ) τ) v + (2 - (1 + σ) τ) v')`, with
`μ, ν > 0` and `σ, τ ∈ [-1, 1]`; `τ = ±1` only on the collars, `σ = ±1` off the diagonal. -/
theorem exists_cornerPlan_fderiv (v v' : ℝ × ℝ) (hε : 0 < ε) (lam : ℝ) (hlam : 0 < lam)
    (hΩ : ContDiff ℝ ∞ Ω) (hP : ContDiff ℝ ∞ P) {q : ℝ × ℝ} (hΩ' : 0 < deriv Ω q.2)
    (hPpos : 0 ≤ P q.2) (hPq : deriv P q.2 = deriv Ω q.2) :
    ∃ μ ν σ τ : ℝ, 0 < μ ∧ 0 < ν ∧ |σ| ≤ 1 ∧ |τ| ≤ 1 ∧ (-2 < q.1 → -1 < τ) ∧ (q.1 < 2 → τ < 1) ∧
      (3 / 2 * ε < lam * q.1 + turnStep (q.1 / 2) * P q.2 → σ = 1) ∧
      (lam * q.1 + turnStep (q.1 / 2) * P q.2 < -(3 / 2 * ε) → σ = -1) ∧
      fderiv ℝ (cornerPlan v v' ε lam Ω P) q (1, 0) =
        (μ * (σ - 1) * v.1 + μ * (σ + 1) * v'.1, μ * (σ - 1) * v.2 + μ * (σ + 1) * v'.2) ∧
      fderiv ℝ (cornerPlan v v' ε lam Ω P) q (0, 1) =
        (-(ν * (2 + (1 - σ) * τ)) * v.1 + -(ν * (2 - (1 + σ) * τ)) * v'.1,
          -(ν * (2 + (1 - σ) * τ)) * v.2 + -(ν * (2 - (1 + σ) * τ)) * v'.2) := by
  have hR : DifferentiableAt ℝ (cornerPlan v v' ε lam Ω P) q :=
    (contDiff_cornerPlan v v' ε lam hΩ hP).differentiable (by simp) q
  have hdt := (hasDerivAt_turnStep (q.1 / 2)).2
  have hP' : HasDerivAt P (deriv Ω q.2) q.2 := by
    have h := (hP.differentiable (by simp) q.2).hasDerivAt
    rwa [hPq] at h
  refine ⟨(lam + deriv turnStep (q.1 / 2) / 2 * P q.2) / 2, deriv Ω q.2 / 2,
    deriv smoothAbs ((lam * q.1 + turnStep (q.1 / 2) * P q.2) / ε), turnStep (q.1 / 2),
    ?_, by linarith, abs_deriv_smoothAbs_le _, abs_turnStep_le _,
    fun h => neg_one_lt_turnStep (by linarith), fun h => turnStep_lt_one (by linarith),
    fun h => deriv_smoothAbs_of_three_halves_lt ?_,
    fun h => deriv_smoothAbs_of_lt_neg_three_halves ?_, ?_, ?_⟩
  · have := mul_nonneg (div_nonneg hdt zero_le_two) hPpos
    linarith
  · rw [lt_div_iff₀ hε]
    exact h
  · rw [div_lt_iff₀ hε]
    linarith
  · rw [fderiv_fst_eq hR (hasDerivAt_cornerPlan_fst v v' hε.ne' lam Ω P q.1 q.2)]
  · rw [fderiv_snd_eq hR (hasDerivAt_cornerPlan_snd v v' hε.ne' lam q.1
      (hΩ.differentiable (by simp) q.2).hasDerivAt hP')]
    refine Prod.ext ?_ ?_ <;> · simp only; ring

end Derivative

/-! ### The plans of the two cells of the curl -/

/-- The direction `axis 0` is `(1, 0)`. -/
private theorem axis_zero : axis 0 = (1, 0) := rfl

/-- The direction `axis 1` is `(0, 1)`. -/
private theorem axis_one : axis 1 = (0, 1) := rfl

/-- The direction `axis 2` is `(-1, 0)`. -/
private theorem axis_two : axis 2 = (-1, 0) := rfl

/-- The direction `axis 3` is `(0, -1)`. -/
private theorem axis_three : axis 3 = (0, -1) := rfl

/-- The levels of the first cell increase. -/
theorem deriv_curlLevelOne_pos (Y : ℝ) : 0 < deriv curlLevelOne Y :=
  lt_of_lt_of_le (by norm_num) (le_deriv_cornerLevel (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Y)

/-- The levels of the second cell increase. -/
theorem deriv_curlLevelTwo_pos (Y : ℝ) : 0 < deriv curlLevelTwo Y :=
  lt_of_lt_of_le (by norm_num) (le_deriv_cornerLevel (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Y)

/-- The plan of the first cell is smooth. -/
theorem contDiff_curlPlanOne : ContDiff ℝ ∞ curlPlanOne :=
  contDiff_cornerPlan _ _ _ _ contDiff_curlLevelOne
    (contDiff_cornerSpread contDiff_curlLevelOne _ _)

/-- The plan of the second cell is smooth. -/
theorem contDiff_curlPlanTwo : ContDiff ℝ ∞ curlPlanTwo :=
  contDiff_cornerPlan _ _ _ _ contDiff_curlLevelTwo
    (contDiff_cornerSpread contDiff_curlLevelTwo _ _)

/-- The place of a point of the plan of the first cell on its level. -/
theorem curlPlanOne_fst_sub_snd (q : ℝ × ℝ) :
    (curlPlanOne q).1 - (curlPlanOne q).2 =
      1 / 20 * q.1 + turnStep (q.1 / 2) * cornerSpread (57 / 20) (15 / 16) curlLevelOne q.2 := by
  simp only [curlPlanOne, cornerPlan, axis_two, axis_three]
  ring

/-- The place of a point of the plan of the second cell on its level. -/
theorem curlPlanTwo_snd_sub_fst (q : ℝ × ℝ) :
    (curlPlanTwo q).2 - (curlPlanTwo q).1 =
      1 / 20 * q.1 + turnStep (q.1 / 2) * cornerSpread (57 / 20) (1 / 6) curlLevelTwo q.2 := by
  simp only [curlPlanTwo, cornerPlan, axis_zero, axis_one]
  ring

/-- The entry collar of the plan of the first cell: the western arm. -/
theorem curlPlanOne_of_le {q : ℝ × ℝ} (hX : q.1 ≤ -2) (hY : -3 ≤ q.2) :
    curlPlanOne q = (-(57 / 20) + q.1 / 20, curlLevelOne q.2) := by
  have h := cornerPlan_of_le (axis 2) (axis 3) (Ω := curlLevelOne)
    (P := cornerSpread (57 / 20) (15 / 16) curlLevelOne) (by norm_num : (0 : ℝ) < 1 / 20) le_rfl hX
    (curlSpreadOne_pos q.2).le
  rw [cornerSpread_of_ge hY] at h
  rw [show curlPlanOne q = cornerPlan (axis 2) (axis 3) (1 / 20) (1 / 20) curlLevelOne
    (cornerSpread (57 / 20) (15 / 16) curlLevelOne) (q.1, q.2) from rfl, h]
  simp only [axis_two, axis_three]
  refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- The exit collar of the plan of the first cell: the southern arm. -/
theorem curlPlanOne_of_ge {q : ℝ × ℝ} (hX : 2 ≤ q.1) (hY : -3 ≤ q.2) :
    curlPlanOne q = (curlLevelOne q.2, -(57 / 20) - q.1 / 20) := by
  have h := cornerPlan_of_ge (axis 2) (axis 3) (Ω := curlLevelOne)
    (P := cornerSpread (57 / 20) (15 / 16) curlLevelOne) (by norm_num : (0 : ℝ) < 1 / 20) le_rfl hX
    (curlSpreadOne_pos q.2).le
  rw [cornerSpread_of_ge hY] at h
  rw [show curlPlanOne q = cornerPlan (axis 2) (axis 3) (1 / 20) (1 / 20) curlLevelOne
    (cornerSpread (57 / 20) (15 / 16) curlLevelOne) (q.1, q.2) from rfl, h]
  simp only [axis_two, axis_three]
  refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- The entry collar of the plan of the second cell: the eastern arm. -/
theorem curlPlanTwo_of_le {q : ℝ × ℝ} (hX : q.1 ≤ -2) (hY : -3 ≤ q.2) :
    curlPlanTwo q = (57 / 20 - q.1 / 20, -curlLevelTwo q.2) := by
  have h := cornerPlan_of_le (axis 0) (axis 1) (Ω := curlLevelTwo)
    (P := cornerSpread (57 / 20) (1 / 6) curlLevelTwo) (by norm_num : (0 : ℝ) < 1 / 80)
    (by norm_num : (1 / 80 : ℝ) ≤ 1 / 20) hX (curlSpreadTwo_pos q.2).le
  rw [cornerSpread_of_ge hY] at h
  rw [show curlPlanTwo q = cornerPlan (axis 0) (axis 1) (1 / 80) (1 / 20) curlLevelTwo
    (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) (q.1, q.2) from rfl, h]
  simp only [axis_zero, axis_one]
  refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- The exit collar of the plan of the second cell: the northern arm. -/
theorem curlPlanTwo_of_ge {q : ℝ × ℝ} (hX : 2 ≤ q.1) (hY : -3 ≤ q.2) :
    curlPlanTwo q = (-curlLevelTwo q.2, 57 / 20 + q.1 / 20) := by
  have h := cornerPlan_of_ge (axis 0) (axis 1) (Ω := curlLevelTwo)
    (P := cornerSpread (57 / 20) (1 / 6) curlLevelTwo) (by norm_num : (0 : ℝ) < 1 / 80)
    (by norm_num : (1 / 80 : ℝ) ≤ 1 / 20) hX (curlSpreadTwo_pos q.2).le
  rw [cornerSpread_of_ge hY] at h
  rw [show curlPlanTwo q = cornerPlan (axis 0) (axis 1) (1 / 80) (1 / 20) curlLevelTwo
    (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) (q.1, q.2) from rfl, h]
  simp only [axis_zero, axis_one]
  refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- **The derivative of the plan of the first cell, in normal form.** -/
theorem curlPlanOne_fderiv {q : ℝ × ℝ} (hq : |q.2| ≤ 3) :
    ∃ μ ν σ τ : ℝ, 0 < μ ∧ 0 < ν ∧ |σ| ≤ 1 ∧ |τ| ≤ 1 ∧
      (-(59 / 20) < (curlPlanOne q).1 → -1 < τ) ∧ (-(59 / 20) < (curlPlanOne q).2 → τ < 1) ∧
      (1 / 10 < (curlPlanOne q).1 - (curlPlanOne q).2 → σ = 1) ∧
      ((curlPlanOne q).1 - (curlPlanOne q).2 < -(1 / 10) → σ = -1) ∧
      fderiv ℝ curlPlanOne q (1, 0) = (μ * (1 - σ), -(μ * (1 + σ))) ∧
      fderiv ℝ curlPlanOne q (0, 1) = (ν * (2 + (1 - σ) * τ), ν * (2 - (1 + σ) * τ)) := by
  have hY := abs_le.1 hq
  obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, hτ, h1, h2, h3, h4, e1, e2⟩ :=
    exists_cornerPlan_fderiv (axis 2) (axis 3) (by norm_num : (0 : ℝ) < 1 / 20) (1 / 20)
      (by norm_num) contDiff_curlLevelOne (contDiff_cornerSpread contDiff_curlLevelOne _ _)
      (q := q) (deriv_curlLevelOne_pos q.2) (curlSpreadOne_pos q.2).le
      (deriv_cornerSpread_of_ge contDiff_curlLevelOne hY.1)
  refine ⟨μ, ν, σ, τ, hμ, hν, hσ, hτ, fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_,
    fun h => h4 ?_, ?_, ?_⟩
  · by_contra hX
    rw [curlPlanOne_of_le (not_lt.1 hX) hY.1] at h
    simp only at h
    linarith [not_lt.1 hX]
  · by_contra hX
    rw [curlPlanOne_of_ge (not_lt.1 hX) hY.1] at h
    simp only at h
    linarith [not_lt.1 hX]
  · rw [← curlPlanOne_fst_sub_snd]
    linarith
  · rw [← curlPlanOne_fst_sub_snd]
    linarith
  · rw [show curlPlanOne = cornerPlan (axis 2) (axis 3) (1 / 20) (1 / 20) curlLevelOne
      (cornerSpread (57 / 20) (15 / 16) curlLevelOne) from rfl, e1]
    simp only [axis_two, axis_three]
    refine Prod.ext ?_ ?_ <;> · simp only; ring
  · rw [show curlPlanOne = cornerPlan (axis 2) (axis 3) (1 / 20) (1 / 20) curlLevelOne
      (cornerSpread (57 / 20) (15 / 16) curlLevelOne) from rfl, e2]
    simp only [axis_two, axis_three]
    refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- **The derivative of the plan of the second cell, in normal form.** -/
theorem curlPlanTwo_fderiv {q : ℝ × ℝ} (hq : |q.2| ≤ 3) :
    ∃ μ ν σ τ : ℝ, 0 < μ ∧ 0 < ν ∧ |σ| ≤ 1 ∧ |τ| ≤ 1 ∧
      ((curlPlanTwo q).1 < 59 / 20 → -1 < τ) ∧ ((curlPlanTwo q).2 < 59 / 20 → τ < 1) ∧
      (1 / 40 < (curlPlanTwo q).2 - (curlPlanTwo q).1 → σ = 1) ∧
      ((curlPlanTwo q).2 - (curlPlanTwo q).1 < -(1 / 40) → σ = -1) ∧
      fderiv ℝ curlPlanTwo q (1, 0) = (μ * (σ - 1), μ * (σ + 1)) ∧
      fderiv ℝ curlPlanTwo q (0, 1) = (-(ν * (2 + (1 - σ) * τ)), -(ν * (2 - (1 + σ) * τ))) := by
  have hY := abs_le.1 hq
  obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, hτ, h1, h2, h3, h4, e1, e2⟩ :=
    exists_cornerPlan_fderiv (axis 0) (axis 1) (by norm_num : (0 : ℝ) < 1 / 80) (1 / 20)
      (by norm_num) contDiff_curlLevelTwo (contDiff_cornerSpread contDiff_curlLevelTwo _ _)
      (q := q) (deriv_curlLevelTwo_pos q.2) (curlSpreadTwo_pos q.2).le
      (deriv_cornerSpread_of_ge contDiff_curlLevelTwo hY.1)
  refine ⟨μ, ν, σ, τ, hμ, hν, hσ, hτ, fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_,
    fun h => h4 ?_, ?_, ?_⟩
  · by_contra hX
    rw [curlPlanTwo_of_le (not_lt.1 hX) hY.1] at h
    simp only at h
    linarith [not_lt.1 hX]
  · by_contra hX
    rw [curlPlanTwo_of_ge (not_lt.1 hX) hY.1] at h
    simp only at h
    linarith [not_lt.1 hX]
  · rw [← curlPlanTwo_snd_sub_fst]
    linarith
  · rw [← curlPlanTwo_snd_sub_fst]
    linarith
  · rw [show curlPlanTwo = cornerPlan (axis 0) (axis 1) (1 / 80) (1 / 20) curlLevelTwo
      (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) from rfl, e1]
    simp only [axis_zero, axis_one]
    refine Prod.ext ?_ ?_ <;> · simp only; ring
  · rw [show curlPlanTwo = cornerPlan (axis 0) (axis 1) (1 / 80) (1 / 20) curlLevelTwo
      (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) from rfl, e2]
    simp only [axis_zero, axis_one]
    refine Prod.ext ?_ ?_ <;> · simp only; ring

/-- The plan of the first cell preserves the orientation. -/
theorem curlPlanOne_det_pos (q : ℝ × ℝ) :
    0 < (fderiv ℝ curlPlanOne q (1, 0)).1 * (fderiv ℝ curlPlanOne q (0, 1)).2 -
      (fderiv ℝ curlPlanOne q (1, 0)).2 * (fderiv ℝ curlPlanOne q (0, 1)).1 := by
  rw [show curlPlanOne = cornerPlan (axis 2) (axis 3) (1 / 20) (1 / 20) curlLevelOne
    (cornerSpread (57 / 20) (15 / 16) curlLevelOne) from rfl,
    cornerPlan_det _ _ (by norm_num) _ contDiff_curlLevelOne
      (contDiff_cornerSpread contDiff_curlLevelOne _ _)]
  have h1 := mul_nonneg (div_nonneg (hasDerivAt_turnStep (q.1 / 2)).2 zero_le_two)
    (curlSpreadOne_pos q.2).le
  have h2 := deriv_curlLevelOne_pos q.2
  simp only [axis_two, axis_three]
  have h3 : 0 < (1 / 20 + deriv turnStep (q.1 / 2) / 2 *
      cornerSpread (57 / 20) (15 / 16) curlLevelOne q.2) * deriv curlLevelOne q.2 :=
    mul_pos (by linarith) h2
  linarith

/-- The plan of the second cell preserves the orientation. -/
theorem curlPlanTwo_det_pos (q : ℝ × ℝ) :
    0 < (fderiv ℝ curlPlanTwo q (1, 0)).1 * (fderiv ℝ curlPlanTwo q (0, 1)).2 -
      (fderiv ℝ curlPlanTwo q (1, 0)).2 * (fderiv ℝ curlPlanTwo q (0, 1)).1 := by
  rw [show curlPlanTwo = cornerPlan (axis 0) (axis 1) (1 / 80) (1 / 20) curlLevelTwo
    (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) from rfl,
    cornerPlan_det _ _ (by norm_num) _ contDiff_curlLevelTwo
      (contDiff_cornerSpread contDiff_curlLevelTwo _ _)]
  have h1 := mul_nonneg (div_nonneg (hasDerivAt_turnStep (q.1 / 2)).2 zero_le_two)
    (curlSpreadTwo_pos q.2).le
  have h2 := deriv_curlLevelTwo_pos q.2
  simp only [axis_zero, axis_one]
  have h3 : 0 < (1 / 20 + deriv turnStep (q.1 / 2) / 2 *
      cornerSpread (57 / 20) (1 / 6) curlLevelTwo q.2) * deriv curlLevelTwo q.2 :=
    mul_pos (by linarith) h2
  linarith

/-! ### The height of the two cells -/

/-- The height of the two cells is smooth. -/
theorem contDiff_curlHeight : ContDiff ℝ ∞ curlHeight :=
  (contDiff_euclidean.1 contDiff_id 2).div_const 30

/-- The height of the two cells increases with the third coordinate. -/
theorem fderiv_curlHeight_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < fderiv ℝ curlHeight p (EuclideanSpace.single 2 1) := by
  have h : HasFDerivAt curlHeight
      ((30 : ℝ)⁻¹ • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
    have h0 := ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).const_smul ((30 : ℝ)⁻¹)
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [curlHeight, div_eq_inv_mul]
  rw [h.fderiv]
  simp

end Skein.KCF
