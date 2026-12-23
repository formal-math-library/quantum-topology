/-
The motions of the coordinates that belong to a bend, there and back.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Transfer

/-!
# The two motions of a bend

Along every vertical line a bend raises the height by an amount between `-5` and `5`, faded out
beyond `reach`.  Switching the amount on gives the motion which carries the levels to the graph of
the bend, and its reverse carries the graph back.  Both are written down together with their
differentials.

## Main definitions

* `Sutured.GoodSurface.lift`, `Sutured.GoodSurface.drop`: the faded translation and its inverse.
* `Sutured.GoodSurface.Window.Bend.push`, `Sutured.GoodSurface.Window.Bend.pull`: the motions.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface

/-- The cutoff is critical where it is one. -/
theorem deriv_cutoff_of_abs_le {x : ℝ} (h : |x| ≤ 1) : deriv cutoff x = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
    rw [cutoff_eq_one h]
    exact cutoff_le_one y)

/-- The cutoff is critical where it vanishes. -/
theorem deriv_cutoff_of_two_le {x : ℝ} (h : 2 ≤ |x|) : deriv cutoff x = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
    rw [cutoff_eq_zero h]
    exact cutoff_nonneg y)

theorem continuous_deriv_cutoff : Continuous (deriv cutoff) :=
  contDiff_cutoff.continuous_deriv (by simp)

theorem reach_pos : 0 < reach :=
  lt_of_lt_of_le (by norm_num) ten_le_reach

theorem abs_div_reach_le {v : ℝ} (h : |v| ≤ reach) : |v / reach| ≤ 1 := by
  rwa [abs_div, abs_of_pos reach_pos, div_le_one reach_pos]

theorem two_le_abs_div_reach {v : ℝ} (h : 2 * reach ≤ |v|) : 2 ≤ |v / reach| := by
  rwa [abs_div, abs_of_pos reach_pos, le_div_iff₀ reach_pos]

/-- The translation by `a`, faded out beyond `reach`. -/
def lift (a v : ℝ) : ℝ :=
  v + a * cutoff (v / reach)

/-- The derivative of `lift a` at `v`. -/
def slope (a v : ℝ) : ℝ :=
  1 + a * (deriv cutoff (v / reach) * (1 / reach))

theorem hasDerivAt_lift (a v : ℝ) : HasDerivAt (lift a) (slope a v) v :=
  (hasDerivAt_id v).add (HasDerivAt.const_mul a
    (((contDiff_cutoff.differentiable (by simp)) _).hasDerivAt.comp v
      ((hasDerivAt_id v).div_const reach)))

theorem le_slope {a : ℝ} (ha : |a| ≤ 5) (v : ℝ) : 10 / reach ≤ slope a v := by
  have h : |a * (deriv cutoff (v / reach) * (1 / reach))| ≤ 5 * cutoffSlope / reach := by
    rw [abs_mul, abs_mul (deriv _ _), abs_of_pos (one_div_pos.2 reach_pos),
      mul_div_assoc, ← mul_one_div cutoffSlope]
    exact mul_le_mul ha (mul_le_mul_of_nonneg_right (abs_deriv_cutoff_le _)
      (one_div_pos.2 reach_pos).le) (mul_nonneg (abs_nonneg _) (one_div_pos.2 reach_pos).le)
      (by norm_num)
  have h1 : 5 * cutoffSlope / reach + 10 / reach = 1 := by
    rw [← add_div, div_eq_one_iff_eq reach_pos.ne', reach]
  unfold slope
  linarith [(abs_le.1 h).1]

theorem slope_pos {a : ℝ} (ha : |a| ≤ 5) (v : ℝ) : 0 < slope a v :=
  lt_of_lt_of_le (div_pos (by norm_num) reach_pos) (le_slope ha v)

theorem lift_of_abs_le (a : ℝ) {v : ℝ} (h : |v| ≤ reach) : lift a v = v + a := by
  rw [lift, cutoff_eq_one (abs_div_reach_le h), mul_one]

theorem slope_of_abs_le (a : ℝ) {v : ℝ} (h : |v| ≤ reach) : slope a v = 1 := by
  rw [slope, deriv_cutoff_of_abs_le (abs_div_reach_le h), zero_mul, mul_zero, add_zero]

theorem lift_of_le (a : ℝ) {v : ℝ} (h : 2 * reach ≤ |v|) : lift a v = v := by
  rw [lift, cutoff_eq_zero (two_le_abs_div_reach h), mul_zero, add_zero]

theorem slope_of_le (a : ℝ) {v : ℝ} (h : 2 * reach ≤ |v|) : slope a v = 1 := by
  rw [slope, deriv_cutoff_of_two_le (two_le_abs_div_reach h), zero_mul, mul_zero, add_zero]

theorem mul_sub_le_lift_sub {a : ℝ} (ha : |a| ≤ 5) (v w : ℝ) :
    10 / reach * |v - w| ≤ |lift a v - lift a w| := by
  wlog h : w ≤ v generalizing v w
  · rw [abs_sub_comm v, abs_sub_comm (lift a v)]
    exact this w v (not_le.1 h).le
  rw [abs_of_nonneg (sub_nonneg.2 h)]
  refine le_trans ?_ (le_abs_self _)
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hasDerivAt_lift a x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_lift a x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hasDerivAt_lift a x).deriv]; exact le_slope ha x)
    w trivial v trivial h

theorem strictMono_lift {a : ℝ} (ha : |a| ≤ 5) : StrictMono (lift a) :=
  strictMono_of_deriv_pos fun v => by
    rw [(hasDerivAt_lift a v).deriv]
    exact slope_pos ha v

theorem continuous_lift : Continuous fun p : ℝ × ℝ => lift p.1 p.2 :=
  continuous_snd.add (continuous_fst.mul (contDiff_cutoff.continuous.comp
    (continuous_snd.div_const _)))

theorem continuous_slope : Continuous fun p : ℝ × ℝ => slope p.1 p.2 :=
  continuous_const.add (continuous_fst.mul ((continuous_deriv_cutoff.comp
    (continuous_snd.div_const _)).mul continuous_const))

theorem exists_lift_eq {a : ℝ} (ha : |a| ≤ 5) (w : ℝ) : ∃ v, lift a v = w := by
  have h := reach_pos
  have hc : ∀ v, |lift a v - v| ≤ 5 := fun v => by
    rw [lift, add_sub_cancel_left, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one _)).trans ha
  obtain ⟨v, -, hv⟩ := intermediate_value_Icc (a := w - 5) (b := w + 5) (by linarith)
    (fun x _ => (hasDerivAt_lift a x).continuousAt.continuousWithinAt)
    (show w ∈ Icc (lift a (w - 5)) (lift a (w + 5)) from
      ⟨by linarith [(abs_le.1 (hc (w - 5))).2], by linarith [(abs_le.1 (hc (w + 5))).1]⟩)
  exact ⟨v, hv⟩

/-- The inverse of `lift a`. -/
def drop (a w : ℝ) : ℝ :=
  invFun (lift a) w

theorem lift_drop {a : ℝ} (ha : |a| ≤ 5) (w : ℝ) : lift a (drop a w) = w :=
  invFun_eq (exists_lift_eq ha w)

theorem drop_lift {a : ℝ} (ha : |a| ≤ 5) (v : ℝ) : drop a (lift a v) = v :=
  leftInverse_invFun (strictMono_lift ha).injective v

theorem drop_zero (w : ℝ) : drop 0 w = w := by
  have h := drop_lift (a := 0) (by norm_num) w
  rwa [lift, zero_mul, add_zero] at h

theorem drop_of_le {a : ℝ} (ha : |a| ≤ 5) {w : ℝ} (h : 2 * reach ≤ |w|) : drop a w = w :=
  (congrArg (drop a) (lift_of_le a h).symm).trans (drop_lift ha w)

/-- The inverse is continuous in both arguments. -/
theorem continuous_drop_comp {X : Type*} [TopologicalSpace X] {a w : X → ℝ} (ha : Continuous a)
    (hw : Continuous w) (hle : ∀ x, |a x| ≤ 5) : Continuous fun x => drop (a x) (w x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hb : ∀ x, |drop (a x) (w x) - drop (a x₀) (w x₀)| ≤
      reach / 10 * |lift (a x) (drop (a x₀) (w x₀)) - w x| := fun x => by
    have := mul_sub_le_lift_sub (hle x) (drop (a x₀) (w x₀)) (drop (a x) (w x))
    rw [lift_drop (hle x)] at this
    rw [abs_sub_comm]
    calc _ = reach / 10 * (10 / reach * |drop (a x₀) (w x₀) - drop (a x) (w x)|) := by
            field_simp [reach_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith [reach_pos])
  have hlim : Tendsto (fun x => reach / 10 * |lift (a x) (drop (a x₀) (w x₀)) - w x|) (𝓝 x₀)
      (𝓝 0) := by
    have hc : Continuous fun x => reach / 10 * |lift (a x) (drop (a x₀) (w x₀)) - w x| :=
      continuous_const.mul ((continuous_lift.comp (ha.prodMk continuous_const)).sub hw).abs
    simpa [lift_drop (hle x₀)] using hc.tendsto x₀
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun x => (Real.dist_eq _ _).trans_le (hb x)) hlim)

/-- The motion switched on for times in the unit interval. -/
def stage (s : ℝ) : ℝ :=
  max 0 (min 1 s)

theorem stage_mem (s : ℝ) : stage s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[simp]
theorem stage_zero : stage 0 = 0 := by simp [stage]

@[simp]
theorem stage_one : stage 1 = 1 := by simp [stage]

theorem continuous_stage : Continuous stage :=
  continuous_const.max (continuous_const.min continuous_id)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

namespace Window.Bend

variable {W : Window S} (B : W.Bend)

/-- The amount by which the point is raised at the time `s`. -/
def amount (s : ℝ) (x : EuclideanHalfSpace 3) : ℝ :=
  stage s * (cutoff (3 * x.1 0) * B.height (x.1 1))

/-- The rate of the amount by depth. -/
def amountDepth (s : ℝ) (x : EuclideanHalfSpace 3) : ℝ :=
  stage s * (3 * deriv cutoff (3 * x.1 0) * B.height (x.1 1))

/-- The rate of the amount by position. -/
def amountPosition (s : ℝ) (x : EuclideanHalfSpace 3) : ℝ :=
  stage s * (cutoff (3 * x.1 0) * deriv B.height (x.1 1))

theorem abs_amount_le (s : ℝ) (x : EuclideanHalfSpace 3) : |B.amount s x| ≤ 5 := by
  rw [amount, abs_mul, abs_mul, abs_of_nonneg (stage_mem s).1, abs_of_nonneg (cutoff_nonneg _)]
  calc _ ≤ 1 * (1 * 5) := mul_le_mul (stage_mem s).2
        (mul_le_mul (cutoff_le_one _) (B.abs_height_le _) (abs_nonneg _) zero_le_one)
        (by positivity [cutoff_nonneg (3 * x.1 0)]) zero_le_one
    _ = 5 := by norm_num

theorem amount_eq_zero {s : ℝ} {x : EuclideanHalfSpace 3} (h : 1 ≤ x.1 0 ∨ 1 ≤ |x.1 1|) :
    B.amount s x = 0 ∧ B.amountDepth s x = 0 ∧ B.amountPosition s x = 0 := by
  rcases h with h | h
  · have h2 : 2 ≤ |3 * x.1 0| := le_trans (by linarith) (le_abs_self _)
    simp [amount, amountDepth, amountPosition, cutoff_eq_zero h2, deriv_cutoff_of_two_le h2]
  · simp [amount, amountDepth, amountPosition, B.height_eq_zero _ h,
      deriv_eq_zero_of_one_le_abs B.contDiff_height B.height_eq_zero h]

private theorem continuous_coord (j : Fin 3) :
    Continuous fun p : ℝ × EuclideanHalfSpace 3 => p.2.1 j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
    (continuous_subtype_val.comp continuous_snd)

theorem continuous_amount : Continuous (uncurry B.amount) :=
  (continuous_stage.comp continuous_fst).mul
    ((contDiff_cutoff.continuous.comp (continuous_const.mul (continuous_coord 0))).mul
      (B.contDiff_height.continuous.comp (continuous_coord 1)))

theorem continuous_amountDepth : Continuous (uncurry B.amountDepth) :=
  (continuous_stage.comp continuous_fst).mul
    ((continuous_const.mul (continuous_deriv_cutoff.comp
      (continuous_const.mul (continuous_coord 0)))).mul
      (B.contDiff_height.continuous.comp (continuous_coord 1)))

theorem continuous_amountPosition : Continuous (uncurry B.amountPosition) :=
  (continuous_stage.comp continuous_fst).mul
    ((contDiff_cutoff.continuous.comp (continuous_const.mul (continuous_coord 0))).mul
      ((B.contDiff_height.continuous_deriv (by simp)).comp (continuous_coord 1)))

/-- The height of the point which is raised to `x` at the time `s`. -/
def before (s : ℝ) (x : EuclideanHalfSpace 3) : ℝ :=
  drop (B.amount s x) (x.1 2)

theorem continuous_before : Continuous (uncurry B.before) :=
  continuous_drop_comp B.continuous_amount (continuous_coord 2) fun p => B.abs_amount_le p.1 p.2

/-- The motion of the levels to the graph of the bend. -/
def push : Motion where
  src s y := point (y.1 0) (y.1 1) (B.before s y)
  tiltDepth s y := B.amountDepth s y * cutoff (B.before s y / reach)
  tiltPosition s y := B.amountPosition s y * cutoff (B.before s y / reach)
  stretch s y := slope (B.amount s y) (B.before s y)
  continuous_src := (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by
      fin_cases i
      exacts [(continuous_coord 0).max continuous_const, continuous_coord 1, B.continuous_before]))
  continuous_tiltDepth := B.continuous_amountDepth.mul
    (contDiff_cutoff.continuous.comp (B.continuous_before.div_const _))
  continuous_tiltPosition := B.continuous_amountPosition.mul
    (contDiff_cutoff.continuous.comp (B.continuous_before.div_const _))
  continuous_stretch := continuous_slope.comp (B.continuous_amount.prodMk B.continuous_before)
  stretch_pos s y := slope_pos (B.abs_amount_le s y) _
  src_depth s y := by simp [max_eq_left y.2]
  src_position s y := by simp
  src_mem s y hy := by
    simp only [val_point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hm := strictMono_lift (B.abs_amount_le s y)
    have hr : ∀ w, |w| = radius → 2 * reach ≤ |w| := fun w hw => by
      rw [hw]
      unfold radius
      linarith
    have hR : |radius| = radius := abs_of_pos (by unfold radius; linarith [reach_pos])
    refine abs_le.2 ⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
    · rw [lift_of_le _ (hr _ (by rw [abs_neg, hR])), before, lift_drop (B.abs_amount_le s y)]
      exact (abs_le.1 hy).1
    · rw [lift_of_le _ (hr _ hR), before, lift_drop (B.abs_amount_le s y)]
      exact (abs_le.1 hy).2
  tiltDepth_eq_zero s y h := by
    simp [amountDepth, deriv_cutoff_of_abs_le h]
  start y := by
    simp [before, amount, amountDepth, amountPosition, slope, drop_zero, point_coords]
  rest s y h := by
    rw [← or_assoc] at h
    rcases h with h | h
    · obtain ⟨h0, h1, h2⟩ := B.amount_eq_zero (s := s) h
      simp [before, h0, h1, h2, slope, drop_zero, point_coords]
    · have h' : 2 * reach ≤ |y.1 2| := le_trans (by unfold radius; linarith) h
      have hb : B.before s y = y.1 2 := drop_of_le (B.abs_amount_le s y) h'
      simp [hb, slope_of_le _ h', cutoff_eq_zero (two_le_abs_div_reach h'), point_coords]

/-- The height to which the point `x` is raised at the time `s`. -/
def after (s : ℝ) (x : EuclideanHalfSpace 3) : ℝ :=
  lift (B.amount s x) (x.1 2)

/-- The motion of the graph of the bend back to the levels. -/
def pull : Motion where
  src s y := point (y.1 0) (y.1 1) (B.after s y)
  tiltDepth s y := -(B.amountDepth s y * cutoff (y.1 2 / reach)) / slope (B.amount s y) (y.1 2)
  tiltPosition s y :=
    -(B.amountPosition s y * cutoff (y.1 2 / reach)) / slope (B.amount s y) (y.1 2)
  stretch s y := 1 / slope (B.amount s y) (y.1 2)
  continuous_src := (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by
      fin_cases i
      exacts [(continuous_coord 0).max continuous_const, continuous_coord 1,
        continuous_lift.comp (B.continuous_amount.prodMk (continuous_coord 2))]))
  continuous_tiltDepth := (B.continuous_amountDepth.mul
    (contDiff_cutoff.continuous.comp ((continuous_coord 2).div_const _))).neg.div
      (continuous_slope.comp (B.continuous_amount.prodMk (continuous_coord 2)))
      fun p => (slope_pos (B.abs_amount_le p.1 p.2) _).ne'
  continuous_tiltPosition := (B.continuous_amountPosition.mul
    (contDiff_cutoff.continuous.comp ((continuous_coord 2).div_const _))).neg.div
      (continuous_slope.comp (B.continuous_amount.prodMk (continuous_coord 2)))
      fun p => (slope_pos (B.abs_amount_le p.1 p.2) _).ne'
  continuous_stretch := (continuous_const (y := (1 : ℝ))).div
    (continuous_slope.comp (B.continuous_amount.prodMk (continuous_coord 2)))
    fun p => (slope_pos (B.abs_amount_le p.1 p.2) _).ne'
  stretch_pos s y := one_div_pos.2 (slope_pos (B.abs_amount_le s y) _)
  src_depth s y := by simp [max_eq_left y.2]
  src_position s y := by simp
  src_mem s y hy := by
    simp only [val_point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hm := (strictMono_lift (B.abs_amount_le s y)).monotone
    have hr : ∀ w, |w| = radius → lift (B.amount s y) w = w := fun w hw => lift_of_le _ (by
      rw [hw]
      unfold radius
      linarith)
    have hR : |radius| = radius := abs_of_pos (by unfold radius; linarith [reach_pos])
    exact abs_le.2 ⟨(hr _ (by rw [abs_neg, hR])).symm.trans_le (hm (abs_le.1 hy).1),
      (hm (abs_le.1 hy).2).trans_eq (hr _ hR)⟩
  tiltDepth_eq_zero s y h := by
    simp [amountDepth, deriv_cutoff_of_abs_le h]
  start y := by
    simp [after, lift, amount, amountDepth, amountPosition, slope, point_coords]
  rest s y h := by
    rw [← or_assoc] at h
    rcases h with h | h
    · obtain ⟨h0, h1, h2⟩ := B.amount_eq_zero (s := s) h
      simp [after, lift, h0, h1, h2, slope, point_coords]
    · have h' : 2 * reach ≤ |y.1 2| := le_trans (by unfold radius; linarith) h
      simp [after, lift_of_le _ h', slope_of_le _ h', cutoff_eq_zero (two_le_abs_div_reach h'),
        point_coords]

end Window.Bend

end Sutured.GoodSurface
