/-
A great circle of the sphere with a coordinate disc about the north pole.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Logic.Equiv.Bool
import Mathlib.Topology.Order.IntermediateValue

/-!
# The great circle through the north pole

The circle of the points of the unit sphere with middle coordinate zero, run from the north pole,
the coordinate disc about that pole given by orthogonal projection, and the two hemispheres.
-/

noncomputable section

open Set Metric Real

namespace Surface.EmbeddedSphereGraphExamples

/-- The three coordinates of a point of space. -/
def vec (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

theorem norm_vec_sq (a b c : ℝ) : ‖vec a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [vec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- A unit triple as a point of the sphere. -/
def point (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec a b c, by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg (vec a b c)), norm_vec_sq, h,
      Real.sqrt_one]⟩

/-- The north pole. -/
def north : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := point 0 0 1 (by norm_num)

/-- The height over a point of the plane scaled by one half. -/
def height (w : ℂ) : ℝ := √(1 - (w.re / 2) ^ 2 - (w.im / 2) ^ 2)

/-- The squared half-radius is less than one in the unit disc. -/
theorem height_arg_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < 1 - (w.re / 2) ^ 2 - (w.im / 2) ^ 2 := by
  rw [mem_ball_zero_iff] at hw
  have h : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg w]

open scoped Classical in
/-- The disc about the north pole, read by orthogonal projection. -/
def northChart (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if h : 0 ≤ 1 - (w.re / 2) ^ 2 - (w.im / 2) ^ 2 then
    point (w.re / 2) (w.im / 2) (height w) (by
      rw [height, Real.sq_sqrt h]; ring)
  else north

theorem northChart_val {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (northChart w : EuclideanSpace ℝ (Fin 3)) = vec (w.re / 2) (w.im / 2) (height w) := by
  simp [northChart, dif_pos (height_arg_pos hw).le, point]

theorem northChart_apply_zero : northChart 0 = north := by
  apply Subtype.ext
  rw [northChart_val (by simp)]
  simp [height, north, point]

theorem contDiffAt_height {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) height w := by
  unfold height
  refine ContDiffAt.sqrt ?_ (height_arg_pos hw).ne'
  exact (contDiffAt_const.sub ((Complex.reCLM.contDiff.contDiffAt.div_const 2).pow 2)).sub
    ((Complex.imCLM.contDiff.contDiffAt.div_const 2).pow 2)

theorem contDiffAt_vec_height {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => vec (w.re / 2) (w.im / 2) (height w)) w := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i <;> simp only [vec] <;> dsimp
  · exact Complex.reCLM.contDiff.contDiffAt.div_const 2
  · exact Complex.imCLM.contDiff.contDiffAt.div_const 2
  · exact contDiffAt_height hw

theorem eventuallyEq_northChart {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) =ᶠ[nhds w]
      fun z : ℂ => vec (z.re / 2) (z.im / 2) (height z) :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun _ hz => northChart_val hz

theorem det_northChart_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < Matrix.det (Matrix.of ![⇑(northChart w : EuclideanSpace ℝ (Fin 3)),
      ⇑(fderiv ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) w 1),
      ⇑(fderiv ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) w Complex.I)]) := by
  set g : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => vec (z.re / 2) (z.im / 2) (height z) with hg
  have hd : DifferentiableAt ℝ g w := (contDiffAt_vec_height hw).differentiableAt (by simp)
  have hf : fderiv ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) w = fderiv ℝ g w :=
    (eventuallyEq_northChart hw).fderiv_eq
  -- the two partial derivatives, coordinate by coordinate
  have key : ∀ (u : ℂ) (i : Fin 3), fderiv ℝ g w u i =
      fderiv ℝ (fun z => g z i) w u := fun u i => by
    have := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : _ →L[ℝ] ℝ).hasFDerivAt.comp w
      hd.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun this u).symm
  have h0 : fderiv ℝ (fun z => g z 0) w = (1 / 2 : ℝ) • Complex.reCLM := by
    have : (fun z => g z 0) = fun z : ℂ => (1 / 2 : ℝ) • Complex.reCLM z := by
      funext z; simp [hg, vec, div_eq_inv_mul]
    rw [this]
    exact (((1 / 2 : ℝ) • Complex.reCLM).hasFDerivAt).fderiv
  have h1 : fderiv ℝ (fun z => g z 1) w = (1 / 2 : ℝ) • Complex.imCLM := by
    have : (fun z => g z 1) = fun z : ℂ => (1 / 2 : ℝ) • Complex.imCLM z := by
      funext z; simp [hg, vec, div_eq_inv_mul]
    rw [this]
    exact (((1 / 2 : ℝ) • Complex.imCLM).hasFDerivAt).fderiv
  set q := 1 - (w.re / 2) ^ 2 - (w.im / 2) ^ 2 with hq
  have hq0 : 0 < q := height_arg_pos hw
  have hsq : HasFDerivAt (fun z : ℂ => g z 2)
      ((1 / (2 * √q)) • (-(w.re / 2) • Complex.reCLM - (w.im / 2) • Complex.imCLM)) w := by
    have e : (fun z : ℂ => g z 2) = fun z : ℂ => √(1 - (z.re / 2) ^ 2 - (z.im / 2) ^ 2) := by
      funext z; simp [hg, vec, height]
    rw [e]
    refine HasFDerivAt.sqrt ?_ hq0.ne'
    have hr : HasFDerivAt (fun z : ℂ => z.re / 2) ((1 / 2 : ℝ) • Complex.reCLM) w := by
      have := (Complex.reCLM.hasFDerivAt (x := w)).mul_const (1 / 2 : ℝ)
      simpa [div_eq_mul_inv] using this
    have hi : HasFDerivAt (fun z : ℂ => z.im / 2) ((1 / 2 : ℝ) • Complex.imCLM) w := by
      have := (Complex.imCLM.hasFDerivAt (x := w)).mul_const (1 / 2 : ℝ)
      simpa [div_eq_mul_inv] using this
    have := ((hr.pow 2).const_sub 1).sub (hi.pow 2)
    refine this.congr_fderiv ?_
    ext z
    simp
    ring
  have h2 := hsq.fderiv
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hh : √q * √q = q := Real.mul_self_sqrt hq0.le
  have hval : (northChart w : EuclideanSpace ℝ (Fin 3)) = g w := northChart_val hw
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hf, hval, key, h0, h1, h2]
  simp [hg, vec, height, ← hq]
  field_simp
  nlinarith [hh]

theorem injOn_northChart : InjOn northChart (ball (0 : ℂ) 1) := by
  intro a ha b hb e
  have e' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) (congrArg Subtype.val e)
  simp only [northChart_val ha, northChart_val hb] at e'
  simp [vec] at e'
  exact Complex.ext e'.1 e'.2

/-- The great circle, run from the north pole. -/
def loopArc (s : Bool) (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  point ((if s then 1 else -1) * sin (2 * π * t)) 0 (cos (2 * π * t)) (by
    cases s <;> simp [sin_sq_add_cos_sq])

theorem loopArc_apply (s : Bool) (t : ℝ) : (loopArc s t : EuclideanSpace ℝ (Fin 3)) =
    vec ((if s then 1 else -1) * sin (2 * π * t)) 0 (cos (2 * π * t)) := rfl

/-- The direction of a dart of the loop. -/
def loopDirection (s : Bool) : Circle := if s then 1 else Circle.exp π

theorem coe_loopDirection (s : Bool) :
    (loopDirection s : ℂ) = ((if s then 1 else -1 : ℝ) : ℂ) := by
  cases s <;> simp [loopDirection, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem eq_of_sin_cos_eq {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h1 : sin (2 * π * s) = sin (2 * π * t)) (h2 : cos (2 * π * s) = cos (2 * π * t)) :
    s = t := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h2 h1 : ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
  have : s - t = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  have hk0 : k = 0 := by
    have h3 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h4 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
    have h3' : k < 1 := by exact_mod_cast h3
    have h4' : -1 < k := by exact_mod_cast h4
    omega
  rw [hk0, Int.cast_zero] at this
  linarith

/-- The two directions of the loop differ. -/
theorem loopDirection_injective : Function.Injective loopDirection := by
  intro d e h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [coe_loopDirection, Complex.ofReal_re] at this
  revert this
  cases d <;> cases e <;> norm_num

/-- The next direction anticlockwise is the opposite one. -/
theorem exists_turn_loopDirection (d : Bool) : ∃ θ ∈ Ioc 0 (2 * π),
    loopDirection (Equiv.boolNot d) = Circle.exp θ * loopDirection d ∧
      ∀ e : Bool, () = () → ∀ φ ∈ Ioo 0 θ, loopDirection e ≠ Circle.exp φ * loopDirection d := by
  refine ⟨π, ⟨pi_pos, by linarith [pi_pos]⟩, Circle.ext ?_, fun e _ φ hφ h => ?_⟩
  · simp only [Circle.coe_mul, coe_loopDirection, Circle.coe_exp, Complex.exp_pi_mul_I]
    cases d <;> simp
  · have := congrArg (fun z : Circle => (z : ℂ).im) h
    simp only [Circle.coe_mul, coe_loopDirection, Complex.ofReal_im, Complex.mul_im,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, mul_zero, zero_add] at this
    have hs := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    revert this
    cases d <;> cases e <;> simp [hs.ne', hs.ne]

/-- The arc of the loop is continuous. -/
theorem continuousOn_loopArc (s : Bool) : ContinuousOn (loopArc s) (Icc 0 1) := by
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  simp only [Function.comp_def, loopArc_apply, vec]
  fun_prop

/-- The arc of the loop is continuously differentiable. -/
theorem contDiffOn_loopArc (s : Bool) :
    ContDiffOn ℝ 1 (fun t => (loopArc s t : EuclideanSpace ℝ (Fin 3))) (Ioo 0 1) := by
  simp only [loopArc_apply]
  refine (contDiff_euclidean.2 fun i => ?_).contDiffOn
  fin_cases i <;> simp only [vec] <;> dsimp <;> fun_prop

/-- The arc of the loop is regular. -/
theorem deriv_loopArc_ne_zero (s : Bool) (t : ℝ) :
    deriv (fun t => (loopArc s t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  intro h
  simp only [loopArc_apply] at h
  have hd : HasDerivAt (fun t => vec ((if s then 1 else -1) * sin (2 * π * t)) 0
      (cos (2 * π * t)))
      (vec ((if s then 1 else -1) * (cos (2 * π * t) * (2 * π))) 0
        (-sin (2 * π * t) * (2 * π))) t := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i => ?_)
    have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    fin_cases i <;> simp only [vec] <;> dsimp
    · exact ((Real.hasDerivAt_sin _).comp t hl).const_mul _
    · exact hasDerivAt_const _ _
    · exact (Real.hasDerivAt_cos _).comp t hl
  rw [hd.deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 2)) h
  simp [vec, pi_ne_zero] at h0
  have hc : cos (2 * π * t) = 0 := by
    cases s <;> simpa [pi_ne_zero] using h0.1
  simpa [h0.2, hc] using sin_sq_add_cos_sq (2 * π * t)

/-- The loop starts at the north pole. -/
theorem loopArc_zero (s : Bool) : loopArc s 0 = northChart 0 := by
  apply Subtype.ext
  rw [loopArc_apply, northChart_apply_zero]
  simp [north, point]

/-- The other dart runs backwards. -/
theorem loopArc_not (s : Bool) (t : ℝ) : loopArc (Equiv.boolNot s) t = loopArc s (1 - t) := by
  apply Subtype.ext
  rw [loopArc_apply, loopArc_apply]
  have : 2 * π * (1 - t) = 2 * π - 2 * π * t := by ring
  rw [this, sin_two_pi_sub, cos_two_pi_sub]
  cases s <;> simp

/-- The loop is simple. -/
theorem eq_of_loopArc_eq {d e : Bool} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : loopArc d s = loopArc e t) : e = d ∧ t = s ∨ e = Equiv.boolNot d ∧ t = 1 - s := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 2)) (congrArg Subtype.val h)
  simp only [loopArc_apply] at h0
  simp [vec] at h0
  by_cases hde : e = d
  · subst hde
    refine Or.inl ⟨rfl, (eq_of_sin_cos_eq hs ht ?_ h0.2).symm⟩
    cases e <;> simpa using h0.1
  · refine Or.inr ⟨by cases d <;> cases e <;> simp_all, ?_⟩
    have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine eq_of_sin_cos_eq ht hs' ?_ ?_
    · have : 2 * π * (1 - s) = 2 * π - 2 * π * s := by ring
      rw [this, sin_two_pi_sub]
      cases d <;> cases e <;> simp_all
    · have : 2 * π * (1 - s) = 2 * π - 2 * π * s := by ring
      rw [this, cos_two_pi_sub, h0.2]

/-- An initial piece of the loop is a radius. -/
theorem exists_radius_loopArc (s : Bool) : ∃ u ∈ Ioc (0 : ℝ) 1, loopArc s '' Ioo 0 u =
    (fun r : ℝ => northChart ((r : ℂ) * (loopDirection s : ℂ))) '' Ioo 0 1 := by
  refine ⟨1 / 12, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hmem : ∀ r ∈ Ioo (0 : ℝ) 1, ((r : ℂ) * (loopDirection s : ℂ)) ∈ ball (0 : ℂ) 1 :=
    fun r hr => by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hval : ∀ r ∈ Ioo (0 : ℝ) 1, (northChart ((r : ℂ) * (loopDirection s : ℂ)) :
      EuclideanSpace ℝ (Fin 3)) = vec ((if s then 1 else -1) * (r / 2)) 0 √(1 - (r / 2) ^ 2) :=
    fun r hr => by
    rw [northChart_val (hmem r hr), height, coe_loopDirection]
    cases s <;> simp <;> ring_nf
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hb : 0 < 2 * π * t ∧ 2 * π * t < π / 6 :=
      ⟨by have := ht.1; positivity, by nlinarith [ht.2, pi_pos]⟩
    have hsin : sin (2 * π * t) < 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) hb.2
    have hpos : 0 < sin (2 * π * t) :=
      sin_pos_of_pos_of_lt_pi hb.1 (by linarith [pi_pos])
    have hr : 2 * sin (2 * π * t) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, hr, Subtype.ext ?_⟩
    show (northChart _ : EuclideanSpace ℝ (Fin 3)) = _
    rw [hval _ hr, loopArc_apply]
    have hc : √(1 - (2 * sin (2 * π * t) / 2) ^ 2) = cos (2 * π * t) := by
      rw [show 1 - (2 * sin (2 * π * t) / 2) ^ 2 = cos (2 * π * t) ^ 2 by
        rw [cos_sq']; ring]
      exact sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    rw [hc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  · rintro ⟨r, hr, rfl⟩
    have hb1 : arcsin (r / 2) < π / 6 := by
      rw [← arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ π / 6) (by linarith [pi_pos]),
        sin_pi_div_six]
      exact arcsin_lt_arcsin (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num)
    have hb0 : 0 < arcsin (r / 2) := arcsin_pos.2 (by linarith [hr.1])
    refine ⟨arcsin (r / 2) / (2 * π), ⟨by positivity, ?_⟩, Subtype.ext ?_⟩
    · rw [div_lt_iff₀ two_pi_pos]; linarith
    · show (loopArc s _ : EuclideanSpace ℝ (Fin 3)) = (northChart _ : EuclideanSpace ℝ (Fin 3))
      rw [hval r hr, loopArc_apply, mul_div_cancel₀ _ two_pi_pos.ne', cos_arcsin,
        sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])]

/-- In the disc about the pole the loop consists of two radii. -/
theorem exists_radius_of_northChart_eq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (d : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : northChart w = loopArc d t) :
    ∃ e : Bool, () = () ∧ ∃ r ∈ Ioo (0 : ℝ) 1, w = (r : ℂ) * (loopDirection e : ℂ) := by
  have h' := congrArg Subtype.val h
  simp only [northChart_val hw, loopArc_apply] at h'
  have him : w.im = 0 := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have hre : |w.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) (mem_ball_zero_iff.1 hw)
  rcases lt_trichotomy w.re 0 with hn | hz | hp
  · refine ⟨false, rfl, -w.re, ⟨by linarith, by linarith [neg_abs_le w.re]⟩, ?_⟩
    rw [coe_loopDirection]
    exact Complex.ext (by simp) (by simp [him])
  · exfalso
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    simp [vec, height, hz, him] at h2
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h2.symm
    have h3 : (k : ℝ) = t := mul_right_cancel₀ two_pi_pos.ne' (by linarith)
    have : (0 : ℤ) < k ∧ k < 1 :=
      ⟨by exact_mod_cast (h3 ▸ ht.1), by exact_mod_cast (h3 ▸ ht.2)⟩
    omega
  · refine ⟨true, rfl, w.re, ⟨hp, by linarith [le_abs_self w.re]⟩, ?_⟩
    rw [coe_loopDirection]
    exact Complex.ext (by simp) (by simp [him])

/-- An open hemisphere: the points whose middle coordinate has a given sign. -/
def hemisphere (s : Bool) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | 0 < (if s then 1 else -1 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 1}

theorem mem_hemisphere {s : Bool} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ hemisphere s ↔ 0 < (if s then 1 else -1 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 1 :=
  Iff.rfl

/-- The loop covers exactly the great circle. -/
theorem greatCircle_eq :
    (range fun _ : Unit => northChart 0) ∪ ⋃ d, loopArc d '' Ioo 0 1 =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 1 = 0} := by
  ext x
  constructor
  · rintro (⟨-, rfl⟩ | h)
    · show (northChart 0 : EuclideanSpace ℝ (Fin 3)) 1 = 0
      rw [northChart_apply_zero]; simp [north, point, vec]
    · obtain ⟨d, t, -, rfl⟩ := mem_iUnion.1 h
      show (loopArc d t : EuclideanSpace ℝ (Fin 3)) 1 = 0
      simp [loopArc_apply, vec]
  · intro (hx : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0)
    have hn : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
      rw [mem_sphere_zero_iff_norm.1 x.2] at this
      simp [Fin.sum_univ_three, hx] at this
      linarith
    set z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)) 2, (x : EuclideanSpace ℝ (Fin 3)) 0⟩ with hz
    have hz1 : ‖z‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
      simp only [hz]
      rw [show ∀ a b : ℝ, a * a + b * b = b ^ 2 + a ^ 2 from fun a b => by ring, hn, sqrt_one]
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz1
    set θ := toIcoMod two_pi_pos 0 z.arg with hθ
    have hθm : θ ∈ Ico (0 : ℝ) (2 * π) := by
      simpa using toIcoMod_mem_Ico two_pi_pos 0 z.arg
    have hsin : sin θ = (x : EuclideanSpace ℝ (Fin 3)) 0 := by
      rw [hθ, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sin_sub_int_mul_two_pi, Complex.sin_arg,
        hz1, div_one]
    have hcos : cos θ = (x : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [hθ, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, cos_sub_int_mul_two_pi,
        Complex.cos_arg hz0, hz1, div_one]
    rcases hθm.1.eq_or_lt with h | h
    · left
      refine ⟨(), Subtype.ext ?_⟩
      show (northChart 0 : EuclideanSpace ℝ (Fin 3)) = _
      rw [northChart_apply_zero]
      ext i
      fin_cases i <;> simp [north, point, vec, hx, ← hsin, ← hcos, ← h]
    · right
      refine mem_iUnion.2 ⟨true, θ / (2 * π),
        ⟨by positivity, by rw [div_lt_one two_pi_pos]; exact hθm.2⟩, Subtype.ext ?_⟩
      show (loopArc true _ : EuclideanSpace ℝ (Fin 3)) = _
      rw [loopArc_apply, mul_div_cancel₀ _ two_pi_pos.ne']
      ext i
      fin_cases i <;> simp [vec, hx, hsin, hcos]

/-- The great circle as a set. -/
def greatCircle : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 1 = 0}

theorem greatCircle_eq' : greatCircle =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 1 = 0} := rfl

theorem isPreconnected_hemisphere (s : Bool) : IsPreconnected (hemisphere s) := by
  let σ : ℝ := if s then 1 else -1
  have hσ : σ ^ 2 = 1 := by simp only [σ]; cases s <;> norm_num
  let f : ball (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    point (p : ℂ).re (σ * √(1 - (p : ℂ).re ^ 2 - (p : ℂ).im ^ 2)) (p : ℂ).im (by
      have hp := mem_ball_zero_iff.1 p.2
      have : (p : ℂ).re * (p : ℂ).re + (p : ℂ).im * (p : ℂ).im = ‖(p : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [mul_pow, hσ, Real.sq_sqrt (by nlinarith [norm_nonneg (p : ℂ)])]
      ring)
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have hr : range f = hemisphere s := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hp := mem_ball_zero_iff.1 p.2
      have : (p : ℂ).re * (p : ℂ).re + (p : ℂ).im * (p : ℂ).im = ‖(p : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      show 0 < σ * vec _ _ _ 1
      simp only [vec]; dsimp
      rw [← mul_assoc, ← sq, hσ, one_mul]
      exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (p : ℂ)])
    · intro (hx : 0 < σ * (x : EuclideanSpace ℝ (Fin 3)) 1)
      have hn := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
      rw [mem_sphere_zero_iff_norm.1 x.2] at hn
      simp [Fin.sum_univ_three] at hn
      have hb : (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 2⟩ : ℂ) ∈
          ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm,
          Complex.normSq_apply, Real.sqrt_lt' one_pos]
        nlinarith [mul_pos hx hx]
      refine ⟨⟨_, hb⟩, Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [f, point, vec]
      rw [show 1 - (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2
        = (σ * (x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 by rw [mul_pow, hσ]; linarith,
        Real.sqrt_sq hx.le, ← mul_assoc, ← sq, hσ, one_mul]
  rw [← hr]
  refine isPreconnected_range ?_
  refine Continuous.subtype_mk ?_ _
  simp only [vec]
  fun_prop

theorem connectedComponentIn_hemisphere {s : Bool} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ hemisphere s) : connectedComponentIn greatCircleᶜ x = hemisphere s := by
  have hsub : ∀ s, hemisphere s ⊆ greatCircleᶜ := fun s y hy h => by
    rw [mem_hemisphere] at hy
    rw [greatCircle_eq'] at h
    simp only [Set.mem_ofPred_eq] at h
    rw [h, mul_zero] at hy
    exact lt_irrefl 0 hy
  refine Subset.antisymm (fun y hy => ?_)
    ((isPreconnected_hemisphere s).subset_connectedComponentIn hx (hsub s))
  by_contra hys
  have hyc : (y : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := by
    have := connectedComponentIn_subset _ _ hy
    rwa [greatCircle_eq'] at this
  have hc : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (if s then 1 else -1 : ℝ) * (z : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
    (mem_connectedComponentIn (hsub s hx)) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hys, (le_of_lt hx)⟩)
  have := connectedComponentIn_subset _ _ hz
  rw [greatCircle_eq'] at this
  apply this
  cases s <;> simpa using hz0

/-- The half turn about the first axis. -/
def halfTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi ![PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0,
      -PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1, -PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2])

theorem halfTurn_vec (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v = vec (v 0) (-v 1) (-v 2) := by
  ext i
  fin_cases i <;> simp [halfTurn, vec]

theorem norm_halfTurn (v : EuclideanSpace ℝ (Fin 3)) : ‖halfTurn v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), halfTurn_vec, norm_vec_sq,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- The disc about the south pole, the half turn of the one about the north pole. -/
def southChart (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨halfTurn (northChart w), by
    rw [mem_sphere_zero_iff_norm, norm_halfTurn]
    exact mem_sphere_zero_iff_norm.1 (northChart w).2⟩

theorem contDiffOn_southChart :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (southChart w : EuclideanSpace ℝ (Fin 3))) (ball 0 1) :=
  fun _ hw => (halfTurn.contDiff.contDiffAt.comp _ ((contDiffAt_vec_height hw).congr_of_eventuallyEq
    (eventuallyEq_northChart hw))).contDiffWithinAt

theorem injOn_southChart : InjOn southChart (ball (0 : ℂ) 1) := fun a ha b hb e => by
  refine injOn_northChart ha hb (Subtype.ext ?_)
  have h := congrArg Subtype.val e
  change halfTurn _ = halfTurn _ at h
  rw [halfTurn_vec, halfTurn_vec] at h
  ext i
  fin_cases i
  · simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  · simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  · simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h

theorem det_southChart_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < Matrix.det (Matrix.of ![⇑(southChart w : EuclideanSpace ℝ (Fin 3)),
      ⇑(fderiv ℝ (fun z => (southChart z : EuclideanSpace ℝ (Fin 3))) w 1),
      ⇑(fderiv ℝ (fun z => (southChart z : EuclideanSpace ℝ (Fin 3))) w Complex.I)]) := by
  have hd : DifferentiableAt ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) w :=
    ((contDiffAt_vec_height hw).congr_of_eventuallyEq (eventuallyEq_northChart hw)).differentiableAt
      (by simp)
  have hf : ∀ u, fderiv ℝ (fun z => (southChart z : EuclideanSpace ℝ (Fin 3))) w u =
      halfTurn (fderiv ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) w u) := fun u =>
    DFunLike.congr_fun ((halfTurn.hasFDerivAt.comp w hd.hasFDerivAt).fderiv) u
  have h := det_northChart_pos hw
  rw [Matrix.det_fin_three] at h ⊢
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hf] at h ⊢
  simp only [southChart, halfTurn_vec, vec] at h ⊢
  simp at h ⊢
  linarith

theorem disjoint_northChart_southChart :
    Disjoint (northChart '' ball 0 1) (southChart '' ball 0 1) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (congrArg Subtype.val e)
  simp only [southChart] at h
  rw [northChart_val ha, halfTurn_vec, northChart_val hb] at h
  simp [vec, height] at h
  linarith [Real.sqrt_pos.2 (height_arg_pos ha), Real.sqrt_pos.2 (height_arg_pos hb)]

theorem southChart_zero_eq_loopArc : southChart 0 = loopArc true (1 / 2) := by
  apply Subtype.ext
  show halfTurn _ = _
  rw [halfTurn_vec, northChart_apply_zero, loopArc_apply, show 2 * π * (1 / 2 : ℝ) = π by ring]
  simp [north, point, vec]

end Surface.EmbeddedSphereGraphExamples

end
