/-
One parameter as one more component of paths, with a row that is constant outside an interval.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ScalarGreen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily.Neck
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterRow

/-!
# A parameter as a component with a step row

To glue along necks the data have to rest outside an interval of times.  With the rate `σ` which
is `-1` up to `0`, `1` from `1` on and affine between them, a number is a bounded solution of
`u' + σ u = 0` on the line, while on the early ray alone this row is uniquely solvable.  So a
parameter of an equation which moves with it on an interval of times only is one more component of
its paths, and an equation which is uniquely solvable in the paths and the parameter is uniquely
solvable in the paths with one more component.

* `FarTopology.InstantonClosed.exists_stepRow`, `FarTopology.InstantonClosed.exists_endRow`: the
  solutions of the row on the line and of the row of the early ray.
* `FarTopology.InstantonClosed.clampedField`: a field with the parameter as a component.
* `FarTopology.InstantonClosed.clampedField_regular`: its regularity.
-/

open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- The rate: `-1` up to `0`, `1` from `1` on, affine between. -/
def stepRate (t : ℝ) : ℝ := max (-1) (min 1 (2 * t - 1))

/-- The rate is continuous. -/
theorem continuous_stepRate : Continuous stepRate :=
  continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub
    continuous_const))

/-- The rate is at most one. -/
theorem abs_stepRate_le (t : ℝ) : |stepRate t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Up to `0` the rate is `-1`. -/
theorem stepRate_of_le {t : ℝ} (ht : t ≤ 0) : stepRate t = -1 := by
  rw [stepRate, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- From `1` on the rate is `1`. -/
theorem stepRate_of_ge {t : ℝ} (ht : 1 ≤ t) : stepRate t = 1 := by
  rw [stepRate, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The primitive of the rate is the absolute value up to `2`. -/
theorem abs_integral_stepRate_sub_le (t : ℝ) : |(∫ s in (0 : ℝ)..t, stepRate s) - (|t|)| ≤ 2 := by
  have hint : ∀ a b, IntervalIntegrable stepRate volume a b := fun a b =>
    continuous_stepRate.intervalIntegrable a b
  have hmid : ∀ b ∈ Icc (0 : ℝ) 1, |∫ s in (0 : ℝ)..b, stepRate s| ≤ 1 := fun b hb => by
    rw [← norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ =>
      (norm_eq_abs _).trans_le (abs_stepRate_le s)).trans ?_
    rw [one_mul, sub_zero, abs_of_nonneg hb.1]
    exact hb.2
  rcases le_or_gt t 0 with ht | ht
  · have he : ∫ s in (0 : ℝ)..t, stepRate s = -t := by
      rw [intervalIntegral.integral_congr (g := fun _ => (-1 : ℝ)) fun s hs => stepRate_of_le
        ((uIcc_of_ge ht ▸ hs : s ∈ Icc t 0).2)]
      simp
    rw [he, abs_of_nonpos ht, sub_self, abs_zero]
    norm_num
  rw [abs_of_pos ht]
  rcases le_or_gt t 1 with h1 | h1
  · have h := abs_le.1 (hmid t ⟨ht.le, h1⟩)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have he : ∫ s in (1 : ℝ)..t, stepRate s = t - 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => stepRate_of_ge
        ((uIcc_of_le h1.le ▸ hs : s ∈ Icc 1 t).1)]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t), he]
    have h := abs_le.1 (hmid 1 (right_mem_Icc.2 zero_le_one))
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The solution of the row which is one at `0`. -/
def stepKernel (t : ℝ) : ℝ := exp (-∫ s in (0 : ℝ)..t, stepRate s)

/-- The solution of the row is one at `0`. -/
theorem stepKernel_zero : stepKernel 0 = 1 := by simp [stepKernel]

/-- The solution of the row is positive. -/
theorem stepKernel_pos (t : ℝ) : 0 < stepKernel t := exp_pos _

/-- The solution of the row solves it. -/
theorem hasDerivAt_stepKernel (t : ℝ) :
    HasDerivAt stepKernel (-stepRate t * stepKernel t) t :=
  ((continuous_stepRate.integral_hasStrictDerivAt 0 t).hasDerivAt).neg.exp.congr_deriv
    (by simp only [stepKernel, Pi.neg_apply]; ring)

/-- The solution of the row is continuous. -/
theorem continuous_stepKernel : Continuous stepKernel :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_stepKernel t).continuousAt

/-- The solution of the row decays in both directions at the rate one. -/
theorem stepKernel_le (t : ℝ) : stepKernel t ≤ exp 2 * exp (-|t|) := by
  rw [stepKernel, ← exp_add]
  exact exp_le_exp.2 (by linarith [(abs_le.1 (abs_integral_stepRate_sub_le t)).1])

/-- The solutions of the row without right hand side are multiples of one. -/
theorem eq_mul_stepKernel {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (-stepRate t * v t) t) (t : ℝ) : v t = v 0 * stepKernel t := by
  have hq : ∀ s, HasDerivAt (fun r => v r / stepKernel r) 0 s := fun s =>
    ((hv s).div (hasDerivAt_stepKernel s) (stepKernel_pos s).ne').congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun s => (hq s).differentiableAt)
    (fun s => (hq s).deriv) t 0
  rw [stepKernel_zero, div_one, div_eq_iff (stepKernel_pos t).ne'] at h
  exact h

/-- **The row on the line with a right hand side**: a bounded solution operator with values zero
at `0`. -/
theorem exists_stepRow : ∃ P : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ), ∀ f, P f 0 = 0 ∧
    ∀ t, HasDerivAt (P f) (f t - stepRate t * P f t) t := by
  obtain ⟨P, hP⟩ := exists_tanhRow one_pos
  -- the quotient of the solutions of the two rows
  set q : ℝ → ℝ := fun t => stepKernel t * cosh t with hq
  have hqd : ∀ t, HasDerivAt q (q t * (tanh t - stepRate t)) t := fun t =>
    ((hasDerivAt_stepKernel t).mul (Real.hasDerivAt_cosh t)).congr_deriv (by
      have := (cosh_pos t).ne'
      simp only [hq, tanh_eq_sinh_div_cosh]
      field_simp
      ring)
  have hqb : ∀ t, q t ∈ Icc (exp (-3)) (exp 3) := fun t => by
    have h1 := abs_le.1 (abs_integral_stepRate_sub_le t)
    have h2 := log_cosh_mem_Icc t
    have h3 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos]
    have he : q t = exp (log (cosh t) - ∫ s in (0 : ℝ)..t, stepRate s) := by
      rw [exp_sub, exp_log (cosh_pos t)]
      simp only [hq, stepKernel, exp_neg]
      ring
    rw [he]
    exact ⟨exp_le_exp.2 (by linarith [h2.1]), exp_le_exp.2 (by linarith [h2.2])⟩
  have hq0 : ∀ t, 0 < q t := fun t => (exp_pos _).trans_le (hqb t).1
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (hqd t).continuousAt
  set Qi : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (q t)⁻¹)
    (hqc.inv₀ fun t => (hq0 t).ne') (exp (-3))⁻¹ fun t => by
      rw [norm_of_nonneg (inv_nonneg.2 (hq0 t).le)]
      exact inv_anti₀ (exp_pos _) (hqb t).1 with hQi
  set Q : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup q hqc (exp 3) fun t => by
    rw [norm_of_nonneg (hq0 t).le]
    exact (hqb t).2 with hQ
  refine ⟨(ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) Q).comp
    (P.comp (ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) Qi)), fun f => ?_⟩
  obtain ⟨h0, hd⟩ := hP (Qi * f)
  have hval : ∀ t, ((ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) Q).comp
      (P.comp (ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) Qi)) f) t = q t * P (Qi * f) t := fun t => rfl
  refine ⟨by rw [hval, h0, mul_zero], fun t => ?_⟩
  rw [funext hval]
  refine ((hqd t).mul (hd t)).congr_deriv ?_
  have h := mul_inv_cancel₀ (hq0 t).ne'
  simp only [one_mul, BoundedContinuousFunction.coe_mul, Pi.mul_apply, hQi,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  linear_combination (f t) * h

/-- **The row of the early ray** is uniquely solvable. -/
theorem exists_endRow : ∃ P : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ), ∀ (f u : ℝ →ᵇ ℝ),
    (∀ t, HasDerivAt u (f t + u t) t) ↔ u = P f := by
  have huniq : ∀ u : ℝ →ᵇ ℝ, (∀ t, HasDerivAt u (u t) t) → u = 0 := fun u hu =>
    BoundedContinuousFunction.ext fun t => congrFun (Cylinder.eq_zero_of_hasDerivAt (a := -1)
      (C := ‖u‖) (η := 0) (ε := 0) (fun s => (hu s).congr_deriv (by ring)) (Or.inl (by norm_num))
      fun s => by
        simp only [neg_zero, zero_mul, exp_zero]
        linarith [u.norm_coe_le_norm s, norm_eq_abs (u s), norm_nonneg u]) t
  have hb : ∀ (f : ℝ →ᵇ ℝ) s, |f s| ≤ ‖f‖ := fun f s =>
    (norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm s)
  let v : (ℝ →ᵇ ℝ) → ℝ →ᵇ ℝ := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
    (green (-1) f) (continuous_green (by norm_num) f.continuous (hb f)) ‖f‖
    fun t => (norm_eq_abs _).trans_le (by simpa using abs_green_le (a := -1) (by norm_num) (hb f) t)
  have hv : ∀ f t, HasDerivAt (v f) (f t + v f t) t := fun f t =>
    (hasDerivAt_green (a := -1) (by norm_num) f.continuous (hb f) t).congr_deriv (by simp [v])
  have hiff : ∀ (f u : ℝ →ᵇ ℝ), (∀ t, HasDerivAt u (f t + u t) t) ↔ u = v f := fun f u =>
    ⟨fun h => sub_eq_zero.1 (huniq _ fun t => ((h t).sub (hv f t)).congr_deriv (by simp)),
      fun h => h ▸ hv f⟩
  let L : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ) :=
    { toFun := v
      map_add' := fun f g => ((hiff (f + g) (v f + v g)).1 fun t =>
        ((hv f t).add (hv g t)).congr_deriv (by simp; ring)).symm
      map_smul' := fun r f => ((hiff (r • f) (r • v f)).1 fun t =>
        ((hv f t).const_smul r).congr_deriv (by simp; ring)).symm }
  exact ⟨L.mkContinuous 1 fun f => (one_mul ‖f‖).symm ▸
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun t => (norm_eq_abs _).trans_le
      (by simpa [L, v] using abs_green_le (a := -1) (by norm_num) (hb f) t), hiff⟩

/-- The factor that undoes the solution of the row on `[0, l]`. -/
def stepClamp (l t : ℝ) : ℝ := (stepKernel (max 0 (min t l)))⁻¹

/-- The factor is continuous. -/
theorem continuous_stepClamp (l : ℝ) : Continuous (stepClamp l) :=
  (continuous_stepKernel.comp (continuous_const.max (continuous_id.min continuous_const))).inv₀
    fun _ => (stepKernel_pos _).ne'

/-- The factor is bounded. -/
theorem exists_abs_stepClamp_le (l : ℝ) : ∃ K, ∀ t, |stepClamp l t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max 0 l)).exists_bound_of_continuousOn
    (continuous_stepKernel.inv₀ fun s => (stepKernel_pos s).ne').continuousOn
  exact ⟨K, fun t => (norm_eq_abs _).symm.trans_le
    (hK _ ⟨le_max_left _ _, max_le_max le_rfl (min_le_right _ _)⟩)⟩

/-- The factor rests before `0` and after `l`. -/
theorem stepClamp_rest {l : ℝ} (hl : 0 ≤ l) :
    (∀ t, l ≤ t → stepClamp l t = stepClamp l l) ∧ ∀ t, t ≤ 0 → stepClamp l t = stepClamp l 0 :=
  ⟨fun t ht => by simp [stepClamp, min_eq_right ht],
    fun t ht => by simp [stepClamp, min_eq_left (ht.trans hl), min_eq_left hl, max_eq_left ht]⟩

/-- On the interval the factor undoes the solution of the row. -/
theorem stepClamp_window (l t : ℝ) : t ≤ 0 ∨ l ≤ t ∨ stepClamp l t * stepKernel t = 1 := by
  refine or_iff_not_imp_left.2 fun h => or_iff_not_imp_left.2 fun h' => ?_
  rw [stepClamp, min_eq_left (not_le.1 h').le, max_eq_right (not_le.1 h).le,
    inv_mul_cancel₀ (stepKernel_pos t).ne']

/-- A path spliced in a linear image is the image of the spliced path. -/
theorem map_preglue_linear {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V →ₗ[ℝ] W) (b : V) (p p' : ℝ → V) (T t : ℝ) :
    f (preglue b p p' T t) = preglue (f b) (fun s => f (p s)) (fun s => f (p' s)) T t := by
  simp [preglue, map_add, map_sub, map_smul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inclusion of a decaying piece decays. -/
theorem IsDecayingPiece.rowLeft {p d : ℝ → H} {b : H} {C μ : ℝ}
    (h : IsDecayingPiece p d b C μ) :
    IsDecayingPiece (fun s => (rowLeft (p s) : WithLp 2 (H × ℝ)))
      (fun s => FarTopology.InstantonClosed.rowLeft (d s))
      (FarTopology.InstantonClosed.rowLeft b) C μ := by
  refine ⟨fun s => (FarTopology.InstantonClosed.rowLeft).hasFDerivAt.comp_hasDerivAt s
    (h.hasDerivAt s), ?_, ?_, ?_, ?_⟩
  all_goals simp only [norm_rowLeft, ← map_sub]
  exacts [h.norm_le, h.norm_velocity_le, h.norm_sub_le, h.norm_velocity_le_exp]

/-- A piece moved in time is a piece with a larger bound. -/
theorem IsDecayingPiece.comp_add {p d : ℝ → H} {b : H} {C μ : ℝ}
    (h : IsDecayingPiece p d b C μ) (hμ : 0 ≤ μ) (a : ℝ) :
    IsDecayingPiece (fun s => p (s + a)) (fun s => d (s + a)) b (3 * C * exp (μ * |a|)) μ := by
  have hC := h.nonneg
  have hE : 1 ≤ exp (μ * |a|) := one_le_exp (mul_nonneg hμ (abs_nonneg a))
  have hCE : C ≤ 3 * C * exp (μ * |a|) := by nlinarith
  have hb : ‖b‖ ≤ 2 * C := by
    have h0 := h.norm_sub_le 0 le_rfl
    rw [mul_zero, exp_zero, mul_one, norm_sub_rev] at h0
    linarith [norm_le_norm_add_norm_sub' b (p 0), h.norm_le 0]
  -- the decay after the time `-a` and the bound before it
  have key : ∀ {x : ℝ → ℝ}, (∀ u, x u ≤ 3 * C) → (∀ u, 0 ≤ u → x u ≤ C * exp (-μ * u)) →
      ∀ s, 0 ≤ s → x (s + a) ≤ 3 * C * exp (μ * |a|) * exp (-μ * s) := fun {x} hx hx' s hs => by
    rw [mul_assoc, ← exp_add]
    rcases le_or_gt 0 (s + a) with hu | hu
    · refine (hx' _ hu).trans (mul_le_mul (by linarith) (exp_le_exp.2 ?_) (exp_pos _).le
        (by linarith))
      nlinarith [neg_le_abs a]
    · refine (hx _).trans (le_mul_of_one_le_right (by linarith) (one_le_exp ?_))
      nlinarith [neg_le_abs a]
  exact ⟨fun s => (h.hasDerivAt (s + a)).comp_add_const s a,
    fun s => (h.norm_le _).trans hCE, fun s => (h.norm_velocity_le _).trans hCE,
    key (fun u => (_root_.norm_sub_le _ _).trans (by linarith [h.norm_le u])) h.norm_sub_le,
    key (fun u => (h.norm_velocity_le u).trans (by linarith)) h.norm_velocity_le_exp⟩

/-- A field with the parameter as a further component, moved by `c`, and the row of rate `σ`. -/
def clampedField (c σ : ℝ → ℝ) (G : ℝ → ℝ × H → H) (r₀ t : ℝ) (x : WithLp 2 (H × ℝ)) :
    WithLp 2 (H × ℝ) :=
  rowLeft (G t (r₀ + c t * x.snd, x.fst)) + σ t • rowRight x.snd

/-- The derivative of the arguments of the field. -/
def clampedArgument (c : ℝ) : WithLp 2 (H × ℝ) →L[ℝ] ℝ × H :=
  (c • WithLp.sndL 2 ℝ H ℝ).prod (WithLp.fstL 2 ℝ H ℝ)

/-- The brackets with the parameter as a further component. -/
def rowBracket (Λ : H →L[ℝ] H →L[ℝ] H) :
    WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ) :=
  ((ContinuousLinearMap.compL ℝ (WithLp 2 (H × ℝ)) H (WithLp 2 (H × ℝ))) rowLeft).comp
    (((ContinuousLinearMap.compL ℝ (WithLp 2 (H × ℝ)) H H).flip (WithLp.fstL 2 ℝ H ℝ)).comp
      (Λ.comp (WithLp.fstL 2 ℝ H ℝ)))

/-- The value of the brackets. -/
@[simp] theorem rowBracket_apply (Λ : H →L[ℝ] H →L[ℝ] H) (x y : WithLp 2 (H × ℝ)) :
    rowBracket Λ x y = rowLeft (Λ x.fst y.fst) := rfl

variable {G : ℝ → ℝ × H → H} {c σ : ℝ → ℝ} {r₀ : ℝ}

/-- The derivative of the field with the parameter as a component. -/
theorem hasFDerivAt_clampedField (hG : ∀ t, Differentiable ℝ (G t)) (t : ℝ)
    (x : WithLp 2 (H × ℝ)) :
    HasFDerivAt (clampedField c σ G r₀ t)
      (rowLeft.comp ((fderiv ℝ (G t) (r₀ + c t * x.snd, x.fst)).comp (clampedArgument (c t))) +
        σ t • rowRight.comp (WithLp.sndL 2 ℝ H ℝ)) x := by
  have hfun : clampedField c σ G r₀ t =
      fun y => rowLeft (G t (((r₀, 0) : ℝ × H) + clampedArgument (c t) y)) +
        (σ t • rowRight.comp (WithLp.sndL 2 ℝ H ℝ)) y := funext fun y => by
    simp [clampedField, clampedArgument]
  have harg : ((r₀, 0) : ℝ × H) + clampedArgument (c t) x = (r₀ + c t * x.snd, x.fst) := by
    simp [clampedArgument]
  rw [hfun, ← harg]
  have h1 := rowLeft.hasFDerivAt.comp x ((hG t _).hasFDerivAt.comp x
    ((clampedArgument (c t)).hasFDerivAt.const_add ((r₀, 0) : ℝ × H)))
  exact h1.add (σ t • rowRight.comp (WithLp.sndL 2 ℝ H ℝ)).hasFDerivAt

/-- The values of the derivative. -/
theorem fderiv_clampedField_apply (hG : ∀ t, Differentiable ℝ (G t)) (t : ℝ)
    (x u : WithLp 2 (H × ℝ)) :
    fderiv ℝ (clampedField c σ G r₀ t) x u =
      rowLeft (fderiv ℝ (G t) (r₀ + c t * x.snd, x.fst) (0, u.fst) +
        (u.snd * c t) • fderiv ℝ (G t) (r₀ + c t * x.snd, x.fst) (1, 0)) +
        σ t • rowRight u.snd := by
  rw [(hasFDerivAt_clampedField hG t x).fderiv, ← map_smul (fderiv ℝ (G t) _), ← map_add]
  simp [clampedArgument, mul_comm]

/-- The field and its derivative are continuous, and with the brackets they are Lipschitz on
balls. -/
theorem clampedField_regular (hG : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    {Λ : ℝ → H →L[ℝ] H →L[ℝ] H} (hΛ : Continuous Λ)
    (hGK : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t (x y : ℝ × H), ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖G t x - G t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x.2 - Λ t y.2‖ ≤ k * ‖x.2 - y.2‖)
    (hc : Continuous c) {Kc : ℝ} (hcK : ∀ t, |c t| ≤ Kc) (hσ : Continuous σ)
    (hσK : ∀ t, |σ t| ≤ 1) (r₀ : ℝ) :
    (∀ t, Differentiable ℝ (clampedField c σ G r₀ t)) ∧
      Continuous (Function.uncurry (clampedField c σ G r₀)) ∧
      Continuous (Function.uncurry fun t x => fderiv ℝ (clampedField c σ G r₀ t) x) ∧
      (Continuous fun t => rowBracket (Λ t)) ∧
      ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖clampedField c σ G r₀ t x - clampedField c σ G r₀ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (clampedField c σ G r₀ t) x - fderiv ℝ (clampedField c σ G r₀ t) y‖ ≤
          k * ‖x - y‖ ∧
        ‖rowBracket (Λ t) x - rowBracket (Λ t) y‖ ≤ k * ‖x - y‖ := by
  have hs : Continuous fun z : ℝ × WithLp 2 (H × ℝ) => z.2.snd :=
    (WithLp.sndL 2 ℝ H ℝ).continuous.comp continuous_snd
  have harg : Continuous fun z : ℝ × WithLp 2 (H × ℝ) =>
      (z.1, ((r₀ + c z.1 * z.2.snd, z.2.fst) : ℝ × H)) :=
    continuous_fst.prodMk ((continuous_const.add ((hc.comp continuous_fst).mul hs)).prodMk
      ((WithLp.fstL 2 ℝ H ℝ).continuous.comp continuous_snd))
  have hJc : Continuous fun t => clampedArgument (H := H) (c t) := by
    have h : (fun t => clampedArgument (H := H) (c t)) = fun t =>
        c t • (WithLp.sndL 2 ℝ H ℝ).prod (0 : WithLp 2 (H × ℝ) →L[ℝ] H) +
          (0 : WithLp 2 (H × ℝ) →L[ℝ] ℝ).prod (WithLp.fstL 2 ℝ H ℝ) := funext fun t => by
      ext u <;> simp [clampedArgument]
    rw [h]
    exact (hc.smul continuous_const).add continuous_const
  set K := max Kc 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hJn : ∀ t (u : WithLp 2 (H × ℝ)), ‖clampedArgument (c t) u‖ ≤ K * ‖u‖ := fun t u => by
    simp only [clampedArgument, ContinuousLinearMap.prod_apply, Prod.norm_mk, FunLike.coe_smul,
      Pi.smul_apply, norm_smul, norm_eq_abs]
    exact max_le (mul_le_mul ((hcK t).trans (le_max_left _ _))
      ((norm_eq_abs _).symm.trans_le (WithLp.norm_snd_le _ u)) (abs_nonneg _) hK0)
      ((WithLp.norm_fst_le _ u).trans (le_mul_of_one_le_left (norm_nonneg _) hK1))
  refine ⟨fun t x => (hasFDerivAt_clampedField hG t x).differentiableAt, ?_, ?_, ?_, fun r => ?_⟩
  · exact (rowLeft.continuous.comp (hGc.comp harg)).add
      ((hσ.comp continuous_fst).smul (rowRight.continuous.comp hs))
  · simp only [fun t x => (hasFDerivAt_clampedField (c := c) (σ := σ) (r₀ := r₀) hG t x).fderiv]
    exact (continuous_const.clm_comp ((hfc.comp harg).clm_comp (hJc.comp continuous_fst))).add
      ((hσ.comp continuous_fst).smul continuous_const)
  · exact continuous_const.clm_comp (continuous_const.clm_comp (hΛ.clm_comp continuous_const))
  obtain ⟨k, hk, hlip⟩ := hGK (|r₀| + K * r)
  have hb : ∀ t (u : WithLp 2 (H × ℝ)), ‖u‖ ≤ r →
      ‖((r₀, 0) : ℝ × H) + clampedArgument (c t) u‖ ≤ |r₀| + K * r := fun t u hu =>
    (norm_add_le _ _).trans (add_le_add (by simp) ((hJn t u).trans
      (mul_le_mul_of_nonneg_left hu hK0)))
  have hval : ∀ t (u : WithLp 2 (H × ℝ)),
      ((r₀ + c t * u.snd, u.fst) : ℝ × H) = (r₀, 0) + clampedArgument (c t) u := fun t u => by
    simp [clampedArgument]
  refine ⟨k * K * K + 1, by positivity, fun t x y hx hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hlip t _ _ (hb t x hx) (hb t y hy)
  rw [add_sub_add_left_eq_sub, ← map_sub] at h1 h2
  have hsnd : ‖(rowRight ((x - y).snd) : WithLp 2 (H × ℝ))‖ ≤ ‖x - y‖ := by
    rw [show ‖(rowRight ((x - y).snd) : WithLp 2 (H × ℝ))‖ = ‖(x - y).snd‖ by simp [rowRight]]
    exact WithLp.norm_snd_le _ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [clampedField, hval, add_sub_add_comm, ← map_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rowLeft, norm_smul, norm_eq_abs, add_mul, one_mul]
    refine add_le_add (h1.trans ?_) ((mul_le_of_le_one_left (norm_nonneg _) (hσK t)).trans hsnd)
    exact (mul_le_mul_of_nonneg_left (hJn t _) hk).trans
      ((mul_assoc k K _).symm.trans_le (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg hk hK0) hK1) (norm_nonneg _)))
  · rw [(hasFDerivAt_clampedField hG t x).fderiv, (hasFDerivAt_clampedField hG t y).fderiv,
      hval, hval, add_sub_add_right_eq_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    rw [← map_sub, norm_rowLeft, ← sub_apply]
    refine ((fderiv ℝ (G t) _ - fderiv ℝ (G t) _).le_opNorm _).trans ?_
    refine (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left (hJn t _) hk)) (hJn t u)
      (norm_nonneg _) (mul_nonneg hk (mul_nonneg hK0 (norm_nonneg _)))).trans ?_
    rw [show k * (K * ‖x - y‖) * (K * ‖u‖) = k * K * K * ‖x - y‖ * ‖u‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) (norm_nonneg _)) (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    simp only [rowBracket_apply, ← map_sub, norm_rowLeft]
    refine ((Λ t _).le_opNorm _).trans ?_
    refine mul_le_mul ?_ (WithLp.norm_fst_le _ u) (norm_nonneg _) (by positivity)
    have h4 : ‖x.fst - y.fst‖ ≤ ‖x - y‖ := WithLp.norm_fst_le _ (x - y)
    rw [show (x - y).fst = x.fst - y.fst from rfl, map_sub]
    refine ((le_of_eq ?_).trans h3).trans ?_
    · simp [clampedArgument]
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h4 hk).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    · simp [clampedArgument]
    · have : k * 1 ≤ k * (K * K) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK1 hK1) hk
      linarith

end FarTopology.InstantonClosed

end
