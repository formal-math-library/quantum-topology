/-
Functions of modulus one on the flat cube of a prescribed Sobolev regularity.
-/
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Canon.Lemmas.Manifold.CubeFrame

/-!
# The Sobolev classes of the flat cube are distinct

On the flat cube (`Manifold.cubeFrame`, the space of triples of real numbers with the flat
coordinates `θ i = arctan (x i)`), let `s = π / 2 - θ 0` be the distance to a face
(`Manifold.cubeDepth`).  The function `Manifold.cubeTwist p = exp (i s ^ p)` has modulus one, and
its derivatives of order `k` along the frame grow like `s ^ (p - k)` near the face.  So

* `cubeTwist p` is of Sobolev class `L²_1` for `p ≥ 1` and of class `L²_2` for `p ≥ 2`
  (`Manifold.memFrameL2Sobolev_one_cubeTwist`, `Manifold.memFrameL2Sobolev_two_cubeTwist`);
* `cubeTwist (3 / 2)` is not of class `L²_2` and `cubeTwist (5 / 2)` is not of class `L²_3`
  (`Manifold.not_memFrameL2Sobolev_two_cubeTwist`,
  `Manifold.not_memFrameL2Sobolev_three_cubeTwist`).

The derivatives are those of the functions `Manifold.twist0`, ..., `Manifold.twist3` of the real
variable `s`, each minus the derivative of the previous one; a function of `s` which grows like
`s ^ (-1 / 2)` near zero is not square integrable on the cube
(`Manifold.not_memLp_comp_cubeDepth`).
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Complex

noncomputable section

namespace Manifold

/-! ### Phases of a real variable -/

/-- The power `s ^ p` of a real number, as a complex number. -/
def cpowReal (p s : ℝ) : ℂ := ((s ^ p : ℝ) : ℂ)

/-- Powers with a nonnegative exponent are continuous. -/
theorem continuous_cpowReal {p : ℝ} (hp : 0 ≤ p) : Continuous (cpowReal p) :=
  Complex.continuous_ofReal.comp (Real.continuous_rpow_const hp)

/-- The derivative of `s ^ p` at a positive number is `p s ^ (p - 1)`. -/
theorem hasDerivAt_cpowReal (p : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cpowReal p) (p * cpowReal (p - 1) s) s := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).ofReal_comp
  rw [Complex.ofReal_mul] at h
  exact h

/-- The phase `exp (i s ^ p)`. -/
def twist0 (p s : ℝ) : ℂ := cexp (I * cpowReal p s)

/-- Minus the derivative of `Manifold.twist0`: the function `-i p s ^ (p - 1) exp (i s ^ p)`. -/
def twist1 (p s : ℝ) : ℂ := -(p * I * cpowReal (p - 1) s) * twist0 p s

/-- Minus the derivative of `Manifold.twist1`: the second derivative of `exp (i s ^ p)`. -/
def twist2 (p s : ℝ) : ℂ :=
  (p * (p - 1) * I * cpowReal (p - 2) s - (p * cpowReal (p - 1) s) ^ 2) * twist0 p s

/-- Minus the derivative of `Manifold.twist2`: minus the third derivative of `exp (i s ^ p)`. -/
def twist3 (p s : ℝ) : ℂ :=
  (-(p * (p - 1) * (p - 2) * I * cpowReal (p - 3) s) + 3 * (p * cpowReal (p - 1) s) *
    (p * (p - 1) * cpowReal (p - 2) s) + I * (p * cpowReal (p - 1) s) ^ 3) * twist0 p s

/-- The phase has modulus one. -/
theorem norm_twist0 (p s : ℝ) : ‖twist0 p s‖ = 1 := by
  rw [twist0, cpowReal, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The derivative of `Manifold.twist0` at a positive number. -/
theorem hasDerivAt_twist0 (p : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (twist0 p) (-twist1 p s) s := by
  have h : HasDerivAt (twist0 p) _ s := ((hasDerivAt_cpowReal p hs).const_mul I).cexp
  refine h.congr_deriv ?_
  rw [twist1, twist0]
  ring

/-- The derivative of `Manifold.twist1` at a positive number. -/
theorem hasDerivAt_twist1 (p : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (twist1 p) (-twist2 p s) s := by
  have h0 := hasDerivAt_cpowReal (p - 1) hs
  rw [show p - 1 - 1 = p - 2 by ring] at h0
  have h : HasDerivAt (twist1 p) _ s :=
    ((h0.const_mul (p * I)).neg).mul (hasDerivAt_twist0 p hs)
  refine h.congr_deriv ?_
  rw [twist2, twist1]
  push_cast
  simp only [Pi.neg_apply]
  linear_combination (-(p : ℂ) ^ 2 * cpowReal (p - 1) s ^ 2 * twist0 p s) * Complex.I_sq

/-- The derivative of `Manifold.twist2` at a positive number. -/
theorem hasDerivAt_twist2 (p : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (twist2 p) (-twist3 p s) s := by
  have h0 := hasDerivAt_cpowReal (p - 1) hs
  rw [show p - 1 - 1 = p - 2 by ring] at h0
  have h1 := hasDerivAt_cpowReal (p - 2) hs
  rw [show p - 2 - 1 = p - 3 by ring] at h1
  have h : HasDerivAt (twist2 p) _ s := (((h1.const_mul (p * (p - 1) * I)).sub
    ((h0.const_mul (p : ℂ)).pow 2))).mul (hasDerivAt_twist0 p hs)
  refine h.congr_deriv ?_
  rw [twist3, twist1]
  push_cast
  simp only [Pi.sub_apply, Pi.pow_apply]
  linear_combination ((p : ℂ) ^ 2 * (p - 1) * cpowReal (p - 1) s * cpowReal (p - 2) s *
    twist0 p s) * Complex.I_sq

/-- The phase `exp (i s ^ p)` is continuous for `p ≥ 0`. -/
theorem continuous_twist0 {p : ℝ} (hp : 0 ≤ p) : Continuous (twist0 p) :=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_cpowReal hp))

/-- The function `Manifold.twist1` is continuous for `p ≥ 1`. -/
theorem continuous_twist1 {p : ℝ} (hp : 1 ≤ p) : Continuous (twist1 p) :=
  ((continuous_const.mul (continuous_cpowReal (by linarith))).neg).mul
    (continuous_twist0 (by linarith))

/-- The function `Manifold.twist2` is continuous for `p ≥ 2`. -/
theorem continuous_twist2 {p : ℝ} (hp : 2 ≤ p) : Continuous (twist2 p) :=
  ((continuous_const.mul (continuous_cpowReal (by linarith))).sub
    ((continuous_const.mul (continuous_cpowReal (by linarith))).pow 2)).mul
      (continuous_twist0 (by linarith))

/-- For `p = 3 / 2` the second derivative of the phase is at least `(3 / 4) s ^ (-1 / 2)` in
modulus. -/
theorem le_norm_twist2_sq {s : ℝ} (hs : 0 < s) : 9 / 16 * s⁻¹ ≤ ‖twist2 (3 / 2) s‖ ^ 2 := by
  have hr0 : 0 < s ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  have hr2 : (s ^ (-1 / 2 : ℝ)) ^ 2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    exact Real.rpow_neg_one s
  have hc : twist2 (3 / 2) s = (((-(3 / 2 * s ^ (1 / 2 : ℝ)) ^ 2 : ℝ) : ℂ) +
      ((3 / 4 * s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * I) * twist0 (3 / 2) s := by
    rw [twist2, cpowReal, cpowReal, show (3 / 2 - 2 : ℝ) = -1 / 2 by norm_num,
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    push_cast
    ring
  have him : |3 / 4 * s ^ (-1 / 2 : ℝ)| ≤ ‖twist2 (3 / 2) s‖ := by
    rw [hc, norm_mul, norm_twist0, mul_one]
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  calc 9 / 16 * s⁻¹ = (3 / 4 * s ^ (-1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hr2]; norm_num
    _ ≤ ‖twist2 (3 / 2) s‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_trans (le_abs_self _) him) 2

/-- For `p = 5 / 2` the third derivative of the phase is at least `(5 / 16) s ^ (-1 / 2)` in
modulus near zero. -/
theorem le_norm_twist3_sq {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 100) :
    25 / 256 * s⁻¹ ≤ ‖twist3 (5 / 2) s‖ ^ 2 := by
  have hr0 : 0 < s ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  have hr2 : (s ^ (-1 / 2 : ℝ)) ^ 2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
    exact Real.rpow_neg_one s
  have hu0 : 0 ≤ s ^ (3 / 2 : ℝ) := Real.rpow_nonneg hs.le _
  have hu1 : s ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs.le (by linarith) (by norm_num)
  have hr10 : 10 ≤ s ^ (-1 / 2 : ℝ) := by
    have h100 : 100 ≤ (s ^ (-1 / 2 : ℝ)) ^ 2 := by
      rw [hr2, le_inv_comm₀ (by norm_num) hs]
      linarith
    nlinarith
  have hc : twist3 (5 / 2) s =
      (((3 * (5 / 2 * s ^ (3 / 2 : ℝ)) * (15 / 4 * s ^ (1 / 2 : ℝ)) : ℝ) : ℂ) +
      ((-(15 / 8) * s ^ (-1 / 2 : ℝ) + (5 / 2 * s ^ (3 / 2 : ℝ)) ^ 3 : ℝ) : ℂ) * I) *
        twist0 (5 / 2) s := by
    rw [twist3, cpowReal, cpowReal, cpowReal, show (5 / 2 - 3 : ℝ) = -1 / 2 by norm_num,
      show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, show (5 / 2 - 2 : ℝ) = 1 / 2 by norm_num]
    push_cast
    ring
  have him : |-(15 / 8) * s ^ (-1 / 2 : ℝ) + (5 / 2 * s ^ (3 / 2 : ℝ)) ^ 3| ≤
      ‖twist3 (5 / 2) s‖ := by
    rw [hc, norm_mul, norm_twist0, mul_one]
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have h3 : (5 / 2 * s ^ (3 / 2 : ℝ)) ^ 3 ≤ (5 / 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h4 : 5 / 16 * s ^ (-1 / 2 : ℝ) ≤ ‖twist3 (5 / 2) s‖ := by
    refine le_trans ?_ (le_trans (neg_le_abs _) him)
    norm_num at h3
    linarith
  calc 25 / 256 * s⁻¹ = (5 / 16 * s ^ (-1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hr2]; norm_num
    _ ≤ ‖twist3 (5 / 2) s‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2

/-! ### Functions of the distance to a face of the flat cube -/

/-- The distance `π / 2 - arctan (x 0)` to the face `θ 0 = π / 2` of the flat cube. -/
def cubeDepth (x : Fin 3 → ℝ) : ℝ := π / 2 - Real.arctan (x 0)

/-- The distance to the face is positive. -/
theorem cubeDepth_pos (x : Fin 3 → ℝ) : 0 < cubeDepth x :=
  sub_pos.mpr (Real.arctan_lt_pi_div_two _)

/-- The distance to the face is less than the side `π` of the cube. -/
theorem cubeDepth_lt_pi (x : Fin 3 → ℝ) : cubeDepth x < π := by
  have := Real.neg_pi_div_two_lt_arctan (x 0)
  unfold cubeDepth
  linarith

/-- The distance to the face is smooth. -/
theorem contDiff_cubeDepth : ContDiff ℝ ∞ cubeDepth :=
  contDiff_const.sub (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))

/-- Where `x 0` is positive the distance to the face is at most `1 / x 0`. -/
theorem cubeDepth_le_inv {x : Fin 3 → ℝ} (hx : 0 < x 0) : cubeDepth x ≤ (x 0)⁻¹ := by
  rw [cubeDepth, ← Real.arctan_inv_of_pos hx]
  have h := Real.le_tan (Real.arctan_nonneg.mpr (inv_pos.mpr hx).le)
    (Real.arctan_lt_pi_div_two _)
  rwa [Real.tan_arctan] at h

/-- The derivative of the distance to the face. -/
theorem hasFDerivAt_cubeDepth (x : Fin 3 → ℝ) :
    HasFDerivAt cubeDepth
      (-((1 + x 0 ^ 2)⁻¹ • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ))) x := by
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h2 := ((Real.hasDerivAt_arctan (x 0)).comp_hasFDerivAt x h1).const_sub (π / 2)
  rw [one_div] at h2
  exact h2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along the frame of the flat cube of a function of the distance to the face:
minus the derivative of the function along the first field, zero along the others. -/
theorem frameDeriv_cubeFrame_comp_cubeDepth {G : ℝ → V} {G' : V} {x : Fin 3 → ℝ}
    (hG : HasDerivAt G G' (cubeDepth x)) (i : Fin 3) :
    frameDeriv cubeFrame i (fun y => G (cubeDepth y)) x = if i = 0 then -G' else 0 := by
  have h := hG.hasFDerivAt.comp x (hasFDerivAt_cubeDepth x)
  rw [frameDeriv_cubeFrame, show (fun y => G (cubeDepth y)) = G ∘ cubeDepth from rfl, h.fderiv]
  have hx : (1 + x 0 ^ 2 : ℝ) ≠ 0 := by positivity
  by_cases hi : i = 0
  · subst hi
    simp [smul_smul, hx]
  · simp [hi, Ne.symm hi]

/-- If `-G'` is the derivative of `G` on the positive half line, the derivative of `G (s)` along
the first field of the flat cube is `G' (s)`, and the derivatives along the others vanish. -/
theorem frameDeriv_comp_cubeDepth {G G' : ℝ → V} (h : ∀ s, 0 < s → HasDerivAt G (-G' s) s)
    (i : Fin 3) :
    frameDeriv cubeFrame i (fun y => G (cubeDepth y)) =
      if i = 0 then fun y => G' (cubeDepth y) else fun _ => 0 := by
  funext x
  rw [frameDeriv_cubeFrame_comp_cubeDepth (h _ (cubeDepth_pos x))]
  split_ifs <;> simp

/-- On the flat cube a continuously differentiable, square integrable function whose derivatives
along the frame are of class `L²_k` is of class `L²_(k+1)`. -/
theorem memFrameL2Sobolev_cubeFrame_succ [CompleteSpace V] {k : ℕ} {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ 1 f) (h2 : MemLp f 2 (frameVolume cubeFrame))
    (hd : ∀ i, MemFrameL2Sobolev isLocalFrameOn_cubeFrame k (frameDeriv cubeFrame i f)) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame (k + 1) f :=
  ⟨h2, fun i => frameDeriv cubeFrame i f, fun i => ⟨isWeakFrameDeriv_cubeFrame hf i, hd i⟩⟩

omit [NormedSpace ℝ V] in
/-- A continuous function of the distance to the face is square integrable on the flat cube. -/
theorem memLp_comp_cubeDepth {G : ℝ → V} (hG : Continuous G) :
    MemLp (fun x => G (cubeDepth x)) 2 (frameVolume cubeFrame) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG.continuousOn (s := Icc 0 π))
  exact MemLp.of_bound (hG.comp contDiff_cubeDepth.continuous).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨(cubeDepth_pos x).le, (cubeDepth_lt_pi x).le⟩)

/-- If `-G'` is the derivative of `G` on the positive half line and `G (s)` is continuously
differentiable on the flat cube, then `G' (s)` is its weak derivative along the first field. -/
theorem isWeakFrameDeriv_comp_cubeDepth [CompleteSpace V] {G G' : ℝ → V}
    (hc : ContDiff ℝ 1 fun x => G (cubeDepth x))
    (h : ∀ s, 0 < s → HasDerivAt G (-G' s) s) :
    IsWeakFrameDeriv isLocalFrameOn_cubeFrame 0 (fun x => G (cubeDepth x))
      fun x => G' (cubeDepth x) := by
  have h0 := isWeakFrameDeriv_cubeFrame hc 0
  rwa [frameDeriv_comp_cubeDepth h, if_pos rfl] at h0

/-- If `-G'` is the derivative of `G` on the positive half line, `G` is continuous, `G (s)` is
continuously differentiable on the flat cube and `G' (s)` is of class `L²_k`, then `G (s)` is of
class `L²_(k+1)`. -/
theorem memFrameL2Sobolev_comp_cubeDepth_succ [CompleteSpace V] {k : ℕ} {G G' : ℝ → V}
    (hc : ContDiff ℝ 1 fun x => G (cubeDepth x)) (hG : Continuous G)
    (h : ∀ s, 0 < s → HasDerivAt G (-G' s) s)
    (h' : MemFrameL2Sobolev isLocalFrameOn_cubeFrame k fun x => G' (cubeDepth x)) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame (k + 1) fun x => G (cubeDepth x) := by
  refine memFrameL2Sobolev_cubeFrame_succ hc (memLp_comp_cubeDepth hG) fun i => ?_
  rw [frameDeriv_comp_cubeDepth h]
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact h'
  · rw [if_neg hi]
    exact memFrameL2Sobolev_cubeFrame_const k 0

omit [NormedSpace ℝ V] in
/-- A function of the distance `s` to the face whose square is at least `c / s` near `s = 0`,
with `c > 0`, is not square integrable on the flat cube: in the coordinate `x 0` its square
times the density of the volume is at least a multiple of `1 / x 0` near infinity. -/
theorem not_memLp_comp_cubeDepth {G : ℝ → V} {c : ℝ} (hc : 0 < c)
    (hG : ∀ s, 0 < s → s ≤ 1 / 100 → c * s⁻¹ ≤ ‖G s‖ ^ 2) :
    ¬ MemLp (fun x => G (cubeDepth x)) 2 (frameVolume cubeFrame) := by
  intro h
  have h1 : Integrable (fun x => ‖G (cubeDepth x)‖ ^ 2) (frameVolume cubeFrame) :=
    (memLp_two_iff_integrable_sq_norm h.1).mp h
  rw [integrable_cubeFrame_iff] at h1
  let f : Fin 3 → ℝ → ℝ := fun i t =>
    if i = 0 then (Ioi (100 : ℝ)).indicator (fun t => t⁻¹) t else (1 + t ^ 2)⁻¹
  have hf0 : f 0 = (Ioi (100 : ℝ)).indicator fun t => t⁻¹ := by
    funext t
    simp [f]
  have hfm : ∀ i, Measurable (f i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hf0]
      exact measurable_inv.indicator measurableSet_Ioi
    · have : f i = fun t => (1 + t ^ 2)⁻¹ := by
        funext t
        simp [f, hi]
      rw [this]
      exact (measurable_const.add (measurable_id.pow_const 2)).inv
  have hfn : ∀ i t, 0 ≤ f i t := by
    intro i t
    by_cases hi : i = 0
    · subst hi
      rw [hf0]
      exact indicator_nonneg
        (fun t ht => inv_nonneg.mpr (le_trans (by norm_num) (le_of_lt ht))) t
    · simp only [f, hi, if_false]
      positivity
  have hle : ∀ x : Fin 3 → ℝ, ‖∏ i, f i (x i)‖ ≤
      2 / c * (cubeDensity x • ‖G (cubeDepth x)‖ ^ 2) := by
    intro x
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hfn i (x i)), Fin.prod_univ_three,
      cubeDensity, Fin.prod_univ_three, hf0, smul_eq_mul]
    have e1 : f 1 (x 1) = (1 + x 1 ^ 2)⁻¹ := by simp [f]
    have e2 : f 2 (x 2) = (1 + x 2 ^ 2)⁻¹ := by simp [f]
    rw [e1, e2]
    by_cases hx : 100 < x 0
    · rw [indicator_of_mem (show x 0 ∈ Ioi (100 : ℝ) from hx)]
      have hx0 : 0 < x 0 := lt_trans (by norm_num) hx
      have hd : cubeDepth x ≤ 1 / 100 := by
        refine (cubeDepth_le_inv hx0).trans ?_
        rw [one_div]
        exact inv_anti₀ (by norm_num) hx.le
      have hn := hG _ (cubeDepth_pos x) hd
      have hinv : x 0 ≤ (cubeDepth x)⁻¹ := by
        rw [le_inv_comm₀ hx0 (cubeDepth_pos x)]
        exact cubeDepth_le_inv hx0
      have key : (x 0)⁻¹ ≤ 2 / c * ((1 + x 0 ^ 2)⁻¹ * ‖G (cubeDepth x)‖ ^ 2) := by
        have h5 : c * x 0 ≤ ‖G (cubeDepth x)‖ ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_left hinv hc.le) hn
        have h6 : (x 0)⁻¹ ≤ 2 * x 0 * (1 + x 0 ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx0 (by positivity)]
          nlinarith
        calc (x 0)⁻¹ ≤ 2 * x 0 * (1 + x 0 ^ 2)⁻¹ := h6
          _ = 2 / c * ((1 + x 0 ^ 2)⁻¹ * (c * x 0)) := by field_simp
          _ ≤ 2 / c * ((1 + x 0 ^ 2)⁻¹ * ‖G (cubeDepth x)‖ ^ 2) := by gcongr
      calc (x 0)⁻¹ * (1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹
          = (x 0)⁻¹ * ((1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹) := by ring
        _ ≤ (2 / c * ((1 + x 0 ^ 2)⁻¹ * ‖G (cubeDepth x)‖ ^ 2)) *
            ((1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right key (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem (show x 0 ∉ Ioi (100 : ℝ) from hx), zero_mul, zero_mul]
      positivity
  have hint : Integrable (fun x : Fin 3 → ℝ => ∏ i, f i (x i)) volume :=
    (h1.const_mul (2 / c)).mono'
      (Finset.measurable_prod _ fun i _ =>
        (hfm i).comp (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ hle)
  have hzero : ∫ x : Fin 3 → ℝ, ∏ i, f i (x i) = 0 := by
    rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three, hf0, integral_undef, zero_mul,
      zero_mul]
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact not_integrableOn_Ioi_inv
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => Finset.prod_nonneg fun i _ => hfn i (x i)) hint).mp hzero
  have hU : IsOpen {x : Fin 3 → ℝ | 100 < x 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hpos := hU.measure_pos volume ⟨fun _ => 101, by norm_num⟩
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.mp hae))
  have hx' : (100 : ℝ) < x 0 := hx
  show ¬ (∏ i, f i (x i) = 0)
  rw [Fin.prod_univ_three, hf0, indicator_of_mem (show x 0 ∈ Ioi (100 : ℝ) from hx')]
  have e1 : f 1 (x 1) = (1 + x 1 ^ 2)⁻¹ := by simp [f]
  have e2 : f 2 (x 2) = (1 + x 2 ^ 2)⁻¹ := by simp [f]
  rw [e1, e2]
  have hx0 : 0 < x 0 := lt_trans (by norm_num) hx'
  positivity

/-! ### The phases `exp (i s ^ p)` on the flat cube -/

/-- Powers of the distance to the face are smooth on the flat cube. -/
theorem contDiff_cpowReal_cubeDepth (p : ℝ) :
    ContDiff ℝ ∞ fun x => cpowReal p (cubeDepth x) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_cubeDepth.rpow_const_of_ne fun x => (cubeDepth_pos x).ne')

/-- The phase `exp (i s ^ p)` is smooth on the flat cube. -/
theorem contDiff_twist0_cubeDepth (p : ℝ) : ContDiff ℝ ∞ fun x => twist0 p (cubeDepth x) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_cpowReal_cubeDepth _))

/-- The first derivative of the phase `exp (i s ^ p)` is smooth on the flat cube. -/
theorem contDiff_twist1_cubeDepth (p : ℝ) : ContDiff ℝ ∞ fun x => twist1 p (cubeDepth x) :=
  ((contDiff_const.mul (contDiff_cpowReal_cubeDepth _)).neg).mul (contDiff_twist0_cubeDepth p)

/-- The second derivative of the phase `exp (i s ^ p)` is smooth on the flat cube. -/
theorem contDiff_twist2_cubeDepth (p : ℝ) : ContDiff ℝ ∞ fun x => twist2 p (cubeDepth x) :=
  ((contDiff_const.mul (contDiff_cpowReal_cubeDepth _)).sub
    ((contDiff_const.mul (contDiff_cpowReal_cubeDepth _)).pow 2)).mul
      (contDiff_twist0_cubeDepth p)

/-- The function `exp (i s ^ p)` on the flat cube, where `s = π / 2 - arctan (x 0)` is the
distance to a face. -/
def cubeTwist (p : ℝ) (x : Fin 3 → ℝ) : ℂ := twist0 p (cubeDepth x)

/-- The function `Manifold.cubeTwist` has modulus one. -/
theorem norm_cubeTwist (p : ℝ) (x : Fin 3 → ℝ) : ‖cubeTwist p x‖ = 1 := norm_twist0 _ _

/-- For `p ≥ 1` the function `exp (i s ^ p)` is of Sobolev class `L²_1` on the flat cube. -/
theorem memFrameL2Sobolev_one_cubeTwist {p : ℝ} (hp : 1 ≤ p) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame 1 (cubeTwist p) :=
  memFrameL2Sobolev_comp_cubeDepth_succ ((contDiff_twist0_cubeDepth p).of_le (by simp))
    (continuous_twist0 (by linarith)) (fun _ hs => hasDerivAt_twist0 p hs)
    (memLp_comp_cubeDepth (continuous_twist1 hp))

/-- For `p ≥ 2` the function `exp (i s ^ p)` is of Sobolev class `L²_2` on the flat cube. -/
theorem memFrameL2Sobolev_two_cubeTwist {p : ℝ} (hp : 2 ≤ p) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame 2 (cubeTwist p) :=
  memFrameL2Sobolev_comp_cubeDepth_succ ((contDiff_twist0_cubeDepth p).of_le (by simp))
    (continuous_twist0 (by linarith)) (fun _ hs => hasDerivAt_twist0 p hs)
    (memFrameL2Sobolev_comp_cubeDepth_succ ((contDiff_twist1_cubeDepth p).of_le (by simp))
      (continuous_twist1 (by linarith)) (fun _ hs => hasDerivAt_twist1 p hs)
      (memLp_comp_cubeDepth (continuous_twist2 hp)))

/-- The function `exp (i s ^ (3 / 2))` is not of Sobolev class `L²_2` on the flat cube: its
second derivative grows like `s ^ (-1 / 2)` near the face. -/
theorem not_memFrameL2Sobolev_two_cubeTwist :
    ¬ MemFrameL2Sobolev isLocalFrameOn_cubeFrame 2 (cubeTwist (3 / 2)) := by
  intro h
  have h1 := h.of_isWeakFrameDeriv (isWeakFrameDeriv_comp_cubeDepth
    ((contDiff_twist0_cubeDepth _).of_le (by simp)) fun _ hs => hasDerivAt_twist0 _ hs)
  have h2 := h1.of_isWeakFrameDeriv (isWeakFrameDeriv_comp_cubeDepth
    ((contDiff_twist1_cubeDepth _).of_le (by simp)) fun _ hs => hasDerivAt_twist1 _ hs)
  exact not_memLp_comp_cubeDepth (by norm_num) (fun s hs _ => le_norm_twist2_sq hs) h2

/-- The function `exp (i s ^ (5 / 2))` is not of Sobolev class `L²_3` on the flat cube: its
third derivative grows like `s ^ (-1 / 2)` near the face. -/
theorem not_memFrameL2Sobolev_three_cubeTwist :
    ¬ MemFrameL2Sobolev isLocalFrameOn_cubeFrame 3 (cubeTwist (5 / 2)) := by
  intro h
  have h1 := h.of_isWeakFrameDeriv (isWeakFrameDeriv_comp_cubeDepth
    ((contDiff_twist0_cubeDepth _).of_le (by simp)) fun _ hs => hasDerivAt_twist0 _ hs)
  have h2 := h1.of_isWeakFrameDeriv (isWeakFrameDeriv_comp_cubeDepth
    ((contDiff_twist1_cubeDepth _).of_le (by simp)) fun _ hs => hasDerivAt_twist1 _ hs)
  have h3 := h2.of_isWeakFrameDeriv (isWeakFrameDeriv_comp_cubeDepth
    ((contDiff_twist2_cubeDepth _).of_le (by simp)) fun _ hs => hasDerivAt_twist2 _ hs)
  exact not_memLp_comp_cubeDepth (by norm_num) (fun s hs hs' => le_norm_twist3_sq hs hs') h3

end Manifold
