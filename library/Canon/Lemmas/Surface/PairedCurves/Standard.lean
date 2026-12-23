/-
Paired curves on the standard surface: the rims of the holes and the ovals through them.
-/
import Canon.Lemmas.Surface.PairedCurves.Basic
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.StandardHole
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Paired curves on the standard surface

On the standard surface of genus `g` the rim of the `k`-th hole, in the plane `z = 0`, and the
oval in which the plane `x = c_k` through its centre meets the part `y > 0` of the surface cross
once.  These `2 g` curves are paired curves, and they lie left of the cap that is cut off from
`Surface.standard g` to leave one boundary circle.

## Main results

* `Surface.isPairedCurves_standardPairs`: the family.
* `Surface.standardPairs_zero_lt`: it misses the cap.
-/

open Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- A point of the circle has coordinates of square sum one. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith [h]

/-- The first coordinate of a point of the circle given by its angle. -/
theorem circle_exp_re (t : ℝ) : (Circle.exp t : ℂ).re = cos t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The second coordinate of a point of the circle given by its angle. -/
theorem circle_exp_im (t : ℝ) : (Circle.exp t : ℂ).im = sin t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A coordinate of the velocity of a curve of `ℝ³`. -/
theorem deriv_apply_euclidean {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t d : ℝ} (i : Fin 3)
    (hf : DifferentiableAt ℝ f t) (h : HasDerivAt (fun u => f u i) d t) : deriv f t i = d :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).unique h

variable {g : ℕ}

/-- The half chord of the unit disc over the centre of a hole. -/
def ovalTop (k : Fin g) : ℝ := √(1 - holeCentre g k ^ 2)

/-- The `y` coordinate along the oval. -/
def ovalY (k : Fin g) (a : ℝ) : ℝ :=
  (ovalTop k + holeRadius g) / 2 + (ovalTop k - holeRadius g) / 2 * a

/-- The positive factor of the height of the oval. -/
def ovalFactor (k : Fin g) (a : ℝ) : ℝ :=
  (ovalTop k + ovalY k a) * (ovalY k a + holeRadius g) *
    ∏ j ∈ Finset.univ.erase k,
      ((holeCentre g k - holeCentre g j) ^ 2 + ovalY k a ^ 2 - holeRadius g ^ 2)

/-- The hole lies strictly under the unit circle. -/
theorem holeRadius_lt_ovalTop (k : Fin g) : holeRadius g < ovalTop k := by
  have h := StandardModel.disc_pos_of_hole_nonpos (i := k)
    (x := holeCentre g k) (y := holeRadius g) (by
      unfold StandardModel.hole holeCentre holeRadius
      simp)
  exact (Real.lt_sqrt (holeRadius_pos k).le).2 (by linarith)

/-- The factor of the oval is positive for parameters in `[-1, 1]`. -/
theorem ovalFactor_pos (k : Fin g) {a : ℝ} (ha : -1 ≤ a) : 0 < ovalFactor k a := by
  have hr := holeRadius_pos k
  have hlt := holeRadius_lt_ovalTop k
  have hy : holeRadius g ≤ ovalY k a := by
    unfold ovalY
    nlinarith [mul_nonneg (sub_nonneg.2 hlt.le) (show (0 : ℝ) ≤ 1 + a by linarith)]
  refine mul_pos (mul_pos (by linarith) (by linarith)) (Finset.prod_pos fun j hj => ?_)
  have := holeRadius_sq_lt_dist_sq (Finset.ne_of_mem_erase hj)
  nlinarith [sq_nonneg (ovalY k a)]

/-- The point of the oval over the hole `k` at a point of the circle. -/
def ovalPoint (k : Fin g) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[holeCentre g k, ovalY k (z : ℂ).re,
    (ovalTop k - holeRadius g) / 2 * (z : ℂ).im * √(ovalFactor k (z : ℂ).re)]

/-- The oval lies on the standard surface. -/
theorem ovalPoint_mem (k : Fin g) (z : Circle) : ovalPoint k z ∈ standard g := by
  have hz := circle_re_sq_add_im_sq z
  have hpos := ovalFactor_pos k (a := (z : ℂ).re) (by nlinarith [sq_nonneg (z : ℂ).im])
  have hR : ovalTop k ^ 2 = 1 - holeCentre g k ^ 2 :=
    Real.sq_sqrt (by linarith [holeCentre_sq_lt_one k])
  rw [mem_standard_iff]
  show ((ovalTop k - holeRadius g) / 2 * (z : ℂ).im * √(ovalFactor k (z : ℂ).re)) ^ 2 =
    (1 - holeCentre g k ^ 2 - ovalY k (z : ℂ).re ^ 2) * ∏ j : Fin g,
      ((holeCentre g k - holeCentre g j) ^ 2 + ovalY k (z : ℂ).re ^ 2 - holeRadius g ^ 2)
  rw [mul_pow, Real.sq_sqrt hpos.le, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← hR, sub_self, zero_pow two_ne_zero, zero_add, ovalFactor]
  set P := ∏ j ∈ Finset.univ.erase k,
    ((holeCentre g k - holeCentre g j) ^ 2 + ovalY k (z : ℂ).re ^ 2 - holeRadius g ^ 2)
  set R := ovalTop k
  set r := holeRadius g
  have key : ((R - r) / 2 * (z : ℂ).im) ^ 2 =
      (R - ovalY k (z : ℂ).re) * (ovalY k (z : ℂ).re - r) := by
    have e : (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2 := by linarith
    rw [mul_pow, e]
    unfold ovalY
    ring
  rw [key]
  ring

/-- The oval over the hole `k`. -/
def ovalLoop (g : ℕ) (k : Fin g) : C(Circle, standard g) :=
  ⟨fun z => ⟨ovalPoint k z, ovalPoint_mem k z⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold ovalPoint ovalFactor ovalY
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop⟩

/-- The inclusion of the standard surface. -/
def standardVal (g : ℕ) : C(standard g, EuclideanSpace ℝ (Fin 3)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The rims and the ovals. -/
def standardPairs (g : ℕ) : Fin g ⊕ Fin g → C(Circle, standard g) :=
  Sum.elim (holeLoop g) (ovalLoop g)

/-- The rims are smooth. -/
theorem contDiff_holeLoop (k : Fin g) :
    ContDiff ℝ ∞ fun u : ℝ => (holeLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun u => holeCentre g k + holeRadius g * (Circle.exp u : ℂ).re
    simp only [circle_exp_re]
    fun_prop
  · show ContDiff ℝ ∞ fun u => holeRadius g * (Circle.exp u : ℂ).im
    simp only [circle_exp_im]
    fun_prop
  · exact contDiff_const

/-- The height of the oval by the angle. -/
theorem contDiff_sqrt_ovalFactor (k : Fin g) :
    ContDiff ℝ ∞ fun u : ℝ => √(ovalFactor k (cos u)) := by
  refine ContDiff.sqrt ?_ fun u => (ovalFactor_pos k (neg_one_le_cos u)).ne'
  unfold ovalFactor ovalY
  fun_prop

/-- The ovals are smooth. -/
theorem contDiff_ovalLoop (k : Fin g) :
    ContDiff ℝ ∞ fun u : ℝ => (ovalLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · show ContDiff ℝ ∞ fun u => ovalY k (Circle.exp u : ℂ).re
    simp only [circle_exp_re, ovalY]
    fun_prop
  · show ContDiff ℝ ∞ fun u => (ovalTop k - holeRadius g) / 2 * (Circle.exp u : ℂ).im *
      √(ovalFactor k (Circle.exp u : ℂ).re)
    simp only [circle_exp_re, circle_exp_im]
    exact (contDiff_const.mul Real.contDiff_sin).mul (contDiff_sqrt_ovalFactor k)

/-- The velocity of a rim. -/
theorem deriv_holeLoop (k : Fin g) (u : ℝ) :
    deriv (fun u : ℝ => (holeLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3))) u 0 =
        holeRadius g * -sin u ∧
      deriv (fun u : ℝ => (holeLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3))) u 1 =
        holeRadius g * cos u ∧
      deriv (fun u : ℝ => (holeLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3))) u 2 = 0 := by
  have hd := ((contDiff_holeLoop k).differentiable (by simp)) u
  refine ⟨deriv_apply_euclidean 0 hd ?_, deriv_apply_euclidean 1 hd ?_,
    deriv_apply_euclidean 2 hd (hasDerivAt_const u 0)⟩
  · show HasDerivAt (fun u => holeCentre g k + holeRadius g * (Circle.exp u : ℂ).re) _ u
    simp only [circle_exp_re]
    exact ((Real.hasDerivAt_cos u).const_mul _).const_add _
  · show HasDerivAt (fun u => holeRadius g * (Circle.exp u : ℂ).im) _ u
    simp only [circle_exp_im]
    exact (Real.hasDerivAt_sin u).const_mul _

/-- The velocity of an oval. -/
theorem deriv_ovalLoop (k : Fin g) (u : ℝ) :
    deriv (fun u : ℝ => (ovalLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3))) u 0 = 0 ∧
      deriv (fun u : ℝ => (ovalLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3))) u 1 =
        (ovalTop k - holeRadius g) / 2 * -sin u ∧
      (sin u = 0 →
        deriv (fun u : ℝ => (ovalLoop g k (Circle.exp u) : EuclideanSpace ℝ (Fin 3))) u 2 =
          (ovalTop k - holeRadius g) / 2 * cos u * √(ovalFactor k (cos u))) := by
  have hd := ((contDiff_ovalLoop k).differentiable (by simp)) u
  refine ⟨deriv_apply_euclidean 0 hd (hasDerivAt_const u _), deriv_apply_euclidean 1 hd ?_,
    fun hs => deriv_apply_euclidean 2 hd ?_⟩
  · show HasDerivAt (fun u => ovalY k (Circle.exp u : ℂ).re) _ u
    simp only [circle_exp_re, ovalY]
    exact ((Real.hasDerivAt_cos u).const_mul _).const_add _
  · show HasDerivAt (fun u => (ovalTop k - holeRadius g) / 2 * (Circle.exp u : ℂ).im *
      √(ovalFactor k (Circle.exp u : ℂ).re)) _ u
    simp only [circle_exp_re, circle_exp_im]
    have h2 := (((contDiff_sqrt_ovalFactor k).differentiable (by simp)) u).hasDerivAt
    have h := ((Real.hasDerivAt_sin u).const_mul ((ovalTop k - holeRadius g) / 2)).fun_mul h2
    refine h.congr_deriv ?_
    rw [hs]
    ring

/-- **Paired curves on the standard surface**: the rims and the ovals. -/
theorem isPairedCurves_standardPairs (g : ℕ) : IsPairedCurves (𝓡 2) (standardPairs g) := by
  refine IsPairedCurves.of_comp (standardVal g) (contMDiff_standard_val g)
    Subtype.val_injective (fun x => contMDiff_standard_of_comp_val g ?_) ?_
  · rcases x with k | k
    · exact (contDiff_holeLoop k).contMDiff
    · exact (contDiff_ovalLoop k).contMDiff
  refine ⟨fun x => ?_, fun x t => ?_, fun x => ?_, fun k => ?_, fun x y hxy z w => ?_⟩
  · rcases x with k | k
    · exact (contDiff_holeLoop k).contMDiff
    · exact (contDiff_ovalLoop k).contMDiff
  · rw [circleVelocity_normedSpace]
    rcases x with k | k
    · intro h
      replace h : deriv (fun u : ℝ => (holeLoop g k (Circle.exp u) :
          EuclideanSpace ℝ (Fin 3))) t = 0 := h
      obtain ⟨h0, h1, -⟩ := deriv_holeLoop k t
      rw [h] at h0 h1
      have hr := holeRadius_pos k
      have e0 : sin t = 0 := by simpa [hr.ne'] using h0.symm
      have e1 : cos t = 0 := by simpa [hr.ne'] using h1.symm
      have := Real.sin_sq_add_cos_sq t
      rw [e0, e1] at this
      norm_num at this
    · intro h
      replace h : deriv (fun u : ℝ => (ovalLoop g k (Circle.exp u) :
          EuclideanSpace ℝ (Fin 3))) t = 0 := h
      obtain ⟨-, h1, h2⟩ := deriv_ovalLoop k t
      rw [h] at h1
      have hh : 0 < (ovalTop k - holeRadius g) / 2 := by linarith [holeRadius_lt_ovalTop k]
      have e0 : sin t = 0 := by
        rcases mul_eq_zero.1 h1.symm with h' | h'
        · linarith
        · linarith
      have h3 := h2 e0
      rw [h] at h3
      have hs := Real.sqrt_pos.2 (ovalFactor_pos k (neg_one_le_cos t))
      have e1 : cos t = 0 := by
        rcases mul_eq_zero.1 h3.symm with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · linarith
          · exact h''
        · linarith
      have := Real.sin_sq_add_cos_sq t
      rw [e0, e1] at this
      norm_num at this
  · rcases x with k | k
    · exact Subtype.val_injective.comp (holeLoop_injective g k)
    · intro z w h
      replace h : ovalPoint k z = ovalPoint k w := h
      have h1 : ovalY k (z : ℂ).re = ovalY k (w : ℂ).re :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
      have h2 : (ovalTop k - holeRadius g) / 2 * (z : ℂ).im * √(ovalFactor k (z : ℂ).re) =
          (ovalTop k - holeRadius g) / 2 * (w : ℂ).im * √(ovalFactor k (w : ℂ).re) :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
      have hh : 0 < (ovalTop k - holeRadius g) / 2 := by linarith [holeRadius_lt_ovalTop k]
      have hre : (z : ℂ).re = (w : ℂ).re := by
        unfold ovalY at h1
        exact mul_left_cancel₀ hh.ne' (by linarith)
      have hz := circle_re_sq_add_im_sq z
      have hs := Real.sqrt_pos.2 (ovalFactor_pos k (a := (w : ℂ).re)
        (by nlinarith [sq_nonneg (z : ℂ).im]))
      rw [hre] at h2
      exact Circle.ext (Complex.ext hre
        (mul_left_cancel₀ hh.ne' (mul_right_cancel₀ hs.ne' h2)))
  · refine ⟨π / 2, π, ?_, fun z w h => ?_, ?_⟩
    · show (holeParam g k (Circle.exp (π / 2)) : EuclideanSpace ℝ (Fin 3)) =
        ovalPoint k (Circle.exp π)
      ext i
      fin_cases i <;> simp [holeParam, ovalPoint, ovalY]
      ring
    · replace h : holeParam g k z = ovalPoint k w := h
      have h0 : holeCentre g k + holeRadius g * (z : ℂ).re = holeCentre g k :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
      have h1 : holeRadius g * (z : ℂ).im = ovalY k (w : ℂ).re :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
      have h2 : 0 = (ovalTop k - holeRadius g) / 2 * (w : ℂ).im *
          √(ovalFactor k (w : ℂ).re) :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
      have hr := holeRadius_pos k
      have hlt := holeRadius_lt_ovalTop k
      have hw := circle_re_sq_add_im_sq w
      have hz := circle_re_sq_add_im_sq z
      have hs := Real.sqrt_pos.2 (ovalFactor_pos k (a := (w : ℂ).re)
        (by nlinarith [sq_nonneg (w : ℂ).im]))
      have ew : (w : ℂ).im = 0 := by
        rcases mul_eq_zero.1 h2.symm with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · linarith
          · exact h''
        · linarith
      have ez : (z : ℂ).re = 0 := by
        have : holeRadius g * (z : ℂ).re = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hr.ne'
      rw [ew] at hw
      rw [ez] at hz
      unfold ovalY at h1
      have hwre : (w : ℂ).re = -1 := by
        rcases sq_eq_one_iff.1 (show (w : ℂ).re ^ 2 = 1 by linarith) with h' | h'
        · rw [h'] at h1
          rcases sq_eq_one_iff.1 (show (z : ℂ).im ^ 2 = 1 by linarith) with h'' | h'' <;>
            rw [h''] at h1 <;> linarith
        · exact h'
      have hzim : (z : ℂ).im = 1 := by
        rw [hwre] at h1
        exact mul_left_cancel₀ hr.ne' (by linarith)
      exact ⟨Circle.ext (Complex.ext (by simp [ez])
          (by simp [hzim])),
        Circle.ext (Complex.ext (by simp [hwre])
          (by simp [ew]))⟩
    · rw [circleVelocity_normedSpace, circleVelocity_normedSpace, LinearIndependent.pair_iff]
      intro a b hab
      obtain ⟨a0, -, a2⟩ := deriv_holeLoop k (π / 2)
      obtain ⟨b0, -, b2'⟩ := deriv_ovalLoop k π
      have b2 := b2' Real.sin_pi
      replace hab : a • deriv (fun u : ℝ => (holeLoop g k (Circle.exp u) :
            EuclideanSpace ℝ (Fin 3))) (π / 2) +
          b • deriv (fun u : ℝ => (ovalLoop g k (Circle.exp u) :
            EuclideanSpace ℝ (Fin 3))) π = 0 := hab
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hab
      have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, a0, b0, a2,
        b2, Real.sin_pi_div_two, mul_zero, add_zero, zero_add] at e0 e2
      have hr := holeRadius_pos k
      have hh : 0 < (ovalTop k - holeRadius g) / 2 := by linarith [holeRadius_lt_ovalTop k]
      have hs := Real.sqrt_pos.2 (ovalFactor_pos k (neg_one_le_cos π))
      refine ⟨?_, ?_⟩
      · exact (mul_eq_zero.1 e0).resolve_right (by linarith)
      · refine (mul_eq_zero.1 e2).resolve_right ?_
        rw [Real.cos_pi] at hs ⊢
        exact mul_ne_zero (by linarith) hs.ne'
  · intro h
    have hne : ∀ k l : Fin g, k ≠ l → (0 : ℝ) < (holeCentre g k - holeCentre g l) ^ 2 :=
      fun k l hkl => (sq_nonneg _).trans_lt (holeRadius_sq_lt_dist_sq hkl.symm)
    have mixed : ∀ (k l : Fin g), k ≠ l → ∀ z w : Circle, holeParam g k z ≠ ovalPoint l w := by
      intro k l hkl z w h
      have h0 : holeCentre g k + holeRadius g * (z : ℂ).re = holeCentre g l :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
      have := holeRadius_sq_lt_dist_sq hkl.symm
      have hz := circle_re_sq_add_im_sq z
      have e : holeCentre g k - holeCentre g l = -(holeRadius g * (z : ℂ).re) := by linarith
      rw [e] at this
      nlinarith [sq_nonneg (holeRadius g * (z : ℂ).im)]
    rcases x with k | k <;> rcases y with l | l <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hxy
    · replace h : holeParam g k z = holeParam g l w := h
      have h0 : holeCentre g k + holeRadius g * (z : ℂ).re =
          holeCentre g l + holeRadius g * (w : ℂ).re :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
      have hk : StandardModel.hole g k (holeCentre g k + holeRadius g * (z : ℂ).re)
          (holeRadius g * (z : ℂ).im) = 0 := by
        show (holeCentre g k + holeRadius g * (z : ℂ).re - holeCentre g k) ^ 2 +
          (holeRadius g * (z : ℂ).im) ^ 2 - holeRadius g ^ 2 = 0
        linear_combination holeRadius g ^ 2 * circle_re_sq_add_im_sq z
      have h1 : holeRadius g * (z : ℂ).im = holeRadius g * (w : ℂ).im :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
      have hl : StandardModel.hole g l (holeCentre g k + holeRadius g * (z : ℂ).re)
          (holeRadius g * (z : ℂ).im) = 0 := by
        rw [h0, h1]
        show (holeCentre g l + holeRadius g * (w : ℂ).re - holeCentre g l) ^ 2 +
          (holeRadius g * (w : ℂ).im) ^ 2 - holeRadius g ^ 2 = 0
        linear_combination holeRadius g ^ 2 * circle_re_sq_add_im_sq w
      exact (StandardModel.hole_pos_of_hole_nonpos hxy hk.le).ne' hl
    · exact mixed k l hxy z w h
    · exact mixed l k (Ne.symm hxy) w z h.symm
    · have h0 : holeCentre g k = holeCentre g l :=
        congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
      have := hne k l hxy
      rw [h0, sub_self] at this
      norm_num at this

/-- The rims and the ovals lie left of the abscissa `1 - 9 t²` beside the cap of the standard
surface. -/
theorem standardPairs_zero_lt (x : Fin g ⊕ Fin g) (z : Circle) :
    (standardPairs g x z : EuclideanSpace ℝ (Fin 3)) 0 < 1 - 9 * StandardCut.param g ^ 2 := by
  rcases x with k | k
  · show holeCentre g k + holeRadius g * (z : ℂ).re < _
    have h := StandardCut.centre_add_radius_lt k
    have hz := circle_re_sq_add_im_sq z
    have : (z : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
    have hr := holeRadius_pos k
    unfold holeCentre holeRadius at *
    nlinarith
  · show holeCentre g k < _
    have h := StandardCut.centre_add_radius_lt k
    have hr := holeRadius_pos k
    unfold holeCentre holeRadius at *
    linarith

end Surface
