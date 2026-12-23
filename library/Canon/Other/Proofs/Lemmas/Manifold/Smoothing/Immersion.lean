import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.MetricSpace.Thickening

/-!
# An immersion of the punctured three-torus in space

The tube `F(u, v) = 10 γ(u) + r(u) (cos v N(u) + sin v S(u))` about the closed space curve `γ`
with velocity `(sin² u e^{iu}, cos u)`, of radius `r = 1 + sin u / 2`, is an immersed torus, and
its projection to the horizontal plane is an immersion near the two circles `u = 0` and `v = 0`.
Near these circles translate it vertically, near the torus move it along a transverse field which
is vertical near the circles, and wrap the vertical line round an axis by
`(x, y, z) ↦ (eˣ cos z, eˣ sin z, -y)`. This is a periodic local diffeomorphism of a neighbourhood
of the coordinate planes of space, that is an immersion of the torus without a cube.

## Main results

* `Canon.Smoothing.exists_periodic_immersion_space`
* `Canon.Smoothing.exists_periodic_localDiffeomorph_space`
-/

noncomputable section

open Set Real Matrix
open scoped ContDiff Manifold

namespace Canon.Smoothing

/-- The radius of the tube over a point with sine `s`. -/
def radius (s : ℝ) : ℝ := 1 + s / 2

/-- The tube about the space curve. -/
def tube (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![10 * (sin p.1 ^ 3 / 3) + radius (sin p.1) * (cos p.2 * cos p.1 ^ 2 - sin p.2 * sin p.1),
    10 * (cos p.1 ^ 3 / 3 - cos p.1) +
      radius (sin p.1) * (cos p.2 * (cos p.1 * sin p.1) + sin p.2 * cos p.1),
    10 * sin p.1 - radius (sin p.1) * (cos p.2 * sin p.1 ^ 2)]

/-- The radial field of the tube, pointing inwards. -/
def inward (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![-(cos p.2 * cos p.1 ^ 2 - sin p.2 * sin p.1),
    -(cos p.2 * (cos p.1 * sin p.1) + sin p.2 * cos p.1), cos p.2 * sin p.1 ^ 2]

/-- The derivative of the tube along the curve, as a function of cosines and sines. -/
def along (c s C W : ℝ) : Fin 3 → ℝ :=
  ![10 * (s ^ 2 * c) + c / 2 * (C * c ^ 2 - W * s) + radius s * (-(2 * C * c * s) - W * c),
    10 * s ^ 3 + c / 2 * (C * (c * s) + W * c) + radius s * (C * (c ^ 2 - s ^ 2) - W * s),
    10 * c - c / 2 * (C * s ^ 2) - radius s * (2 * C * s * c)]

/-- The derivative of the tube around the curve, as a function of cosines and sines. -/
def around (c s C W : ℝ) : Fin 3 → ℝ :=
  ![radius s * (-(W * c ^ 2) - C * s), radius s * (-(W * (c * s)) + C * c),
    radius s * (W * s ^ 2)]

/-- The Jacobian of the projection of the tube to the horizontal plane. -/
def planeJacobian (c s C W : ℝ) : ℝ :=
  along c s C W 0 * around c s C W 1 - along c s C W 1 * around c s C W 0

theorem radius_pos {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : 0 < radius s := by
  unfold radius
  nlinarith [sq_nonneg c, sq_nonneg (s + 1)]

/-- The projection is an immersion along the two circles. -/
theorem planeJacobian_pos {c s C W : ℝ} (h : c ^ 2 + s ^ 2 = 1) (H : C ^ 2 + W ^ 2 = 1)
    (hm : (1 - c) * (1 - C) = 0) : 0 < planeJacobian c s C W := by
  rcases mul_eq_zero.1 hm with hc | hC
  · obtain rfl : c = 1 := by linarith
    obtain rfl : s = 0 := by nlinarith
    simp only [planeJacobian, along, around, radius, cons_val_zero, cons_val_one]
    nlinarith
  · obtain rfl : C = 1 := by linarith
    obtain rfl : W = 0 := by nlinarith
    have hr := radius_pos h
    have e : planeJacobian c s 1 0 = radius s * (10 * s ^ 2 + c ^ 2 / 2 - radius s * s) := by
      simp only [planeJacobian, along, around, cons_val_zero, cons_val_one]
      linear_combination (radius s * (10 * s ^ 2 + c ^ 2 / 2 - radius s * s)) * h
    rw [e]
    refine mul_pos hr ?_
    unfold radius
    nlinarith [sq_nonneg (s - 1 / 9)]

/-- Where the product `(1 - cos u) (1 - cos v)` is small the projection is an immersion. -/
theorem exists_planeJacobian_pos : ∃ ε, 0 < ε ∧ ∀ c s C W : ℝ, c ^ 2 + s ^ 2 = 1 →
    C ^ 2 + W ^ 2 = 1 → (1 - c) * (1 - C) < ε → 0 < planeJacobian c s C W := by
  let J : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun q => planeJacobian q.1.1 q.1.2 q.2.1 q.2.2
  let m : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun q => (1 - q.1.1) * (1 - q.2.1)
  have hJ : Continuous J := by
    simp only [J, planeJacobian, along, around, radius, cons_val_zero, cons_val_one]
    fun_prop
  have hm : Continuous m := by fun_prop
  let K : Set ((ℝ × ℝ) × ℝ × ℝ) :=
    {q | q.1.1 ^ 2 + q.1.2 ^ 2 = 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ J q ≤ 0}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (IsClosed.inter (isClosed_eq ?_ ?_)
      (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_le hJ continuous_const)))
      (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ × ℝ)) (r := 1) |>.subset ?_)
    any_goals fun_prop
    rintro ⟨⟨c, s⟩, C, W⟩ ⟨h, H, -⟩
    simp only at h H
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, sup_le_iff, norm_eq_abs,
      abs_le]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hpos : ∀ q ∈ K, 0 < m q := fun q ⟨h, H, hle⟩ => by
    have h0 : 0 ≤ m q := mul_nonneg (by nlinarith) (by nlinarith)
    exact h0.lt_of_ne fun e => absurd (planeJacobian_pos h H e.symm) (not_lt.2 hle)
  obtain ⟨ε, hε, hεK⟩ := hK.exists_forall_le' hm.continuousOn hpos
  exact ⟨ε, hε, fun c s C W h H hlt =>
    not_le.1 fun hle => absurd (hεK ((c, s), C, W) ⟨h, H, hle⟩) (not_le.2 hlt)⟩

theorem contDiff_tube : ContDiff ℝ ∞ tube := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [tube, radius] <;> fun_prop

theorem contDiff_inward : ContDiff ℝ ∞ inward := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [inward] <;> fun_prop

theorem hasFDerivAt_tube (p : ℝ × ℝ) :
    HasFDerivAt tube
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (along (cos p.1) (sin p.1) (cos p.2) (sin p.2)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (around (cos p.1) (sin p.1) (cos p.2) (sin p.2))) p := by
  have h := (contDiff_tube.differentiable (by simp) p).hasFDerivAt
  have h1 : fderiv ℝ tube p (1, 0) = along (cos p.1) (sin p.1) (cos p.2) (sin p.2) := by
    have e := (h.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)))
    refine e.unique (hasDerivAt_pi.2 fun i => ?_)
    have hs := hasDerivAt_sin p.1
    have hc := hasDerivAt_cos p.1
    have hr : HasDerivAt (fun u => radius (sin u)) (cos p.1 / 2) p.1 :=
      (hs.div_const 2).const_add 1
    fin_cases i
    · refine (((hs.pow 3).div_const 3).const_mul 10).add (hr.mul
        (((hc.pow 2).const_mul (cos p.2)).sub (hs.const_mul (sin p.2)))) |>.congr_deriv ?_
      simp [along]; ring
    · refine ((((hc.pow 3).div_const 3).sub hc).const_mul 10).add (hr.mul
        (((hc.mul hs).const_mul (cos p.2)).add (hc.const_mul (sin p.2)))) |>.congr_deriv ?_
      simp [along]
      linear_combination (-10 * sin p.1) * sin_sq_add_cos_sq p.1
    · refine (hs.const_mul 10).sub (hr.mul ((hs.pow 2).const_mul (cos p.2))) |>.congr_deriv ?_
      simp [along]; ring
  have h2 : fderiv ℝ tube p (0, 1) = around (cos p.1) (sin p.1) (cos p.2) (sin p.2) := by
    have e := (h.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)))
    refine e.unique (hasDerivAt_pi.2 fun i => ?_)
    have hs := hasDerivAt_sin p.2
    have hc := hasDerivAt_cos p.2
    fin_cases i
    · refine ((((hc.mul_const (cos p.1 ^ 2)).sub (hs.mul_const (sin p.1))).const_mul
        (radius (sin p.1))).const_add (10 * (sin p.1 ^ 3 / 3))).congr_deriv ?_
      simp [around]
    · refine ((((hc.mul_const (cos p.1 * sin p.1)).add (hs.mul_const (cos p.1))).const_mul
        (radius (sin p.1))).const_add (10 * (cos p.1 ^ 3 / 3 - cos p.1))).congr_deriv ?_
      simp [around]
    · refine (((hc.mul_const (sin p.1 ^ 2)).const_mul (radius (sin p.1))).const_sub
        (10 * sin p.1)).congr_deriv ?_
      simp [around]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  rw [show q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, h1, h2]
  simp

/-- Two periods leave the tube and the radial field unchanged. -/
theorem tube_add_period (p : ℝ × ℝ) (m n : ℤ) :
    tube (p.1 + m * (2 * π), p.2 + n * (2 * π)) = tube p ∧
      inward (p.1 + m * (2 * π), p.2 + n * (2 * π)) = inward p := by
  simp only [tube, inward, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, and_self]

/-- The transverse field: vertical near the circles, radial away from them. -/
def field (ε : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  smoothTransition (((1 - cos p.1) * (1 - cos p.2) - ε) / ε) • inward p +
    (1 - smoothTransition (((1 - cos p.1) * (1 - cos p.2) - ε) / ε)) • Pi.single 2 1

theorem contDiff_field (ε : ℝ) : ContDiff ℝ ∞ (field ε) := by
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      smoothTransition (((1 - cos p.1) * (1 - cos p.2) - ε) / ε) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact (hm.smul contDiff_inward).add ((contDiff_const.sub hm).smul contDiff_const)

/-- The horizontal coordinates of a point of space. -/
def horizontal : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

@[simp] theorem horizontal_apply (x : Fin 3 → ℝ) : horizontal x = (x 0, x 1) := rfl

/-- The tube thickened along a field. -/
def thicken (V : ℝ × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  tube (horizontal x) + x 2 • V (horizontal x)

theorem contDiff_thicken {V : ℝ × ℝ → Fin 3 → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (thicken V) :=
  (contDiff_tube.comp horizontal.contDiff).add
    (((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff).smul
      (hV.comp horizontal.contDiff))

/-- The determinant of the thickening, at height zero or along a constant field. -/
theorem det_fderiv_thicken {V : ℝ × ℝ → Fin 3 → ℝ} (hV : ContDiff ℝ ∞ V) (x : Fin 3 → ℝ)
    (hx : x 2 = 0 ∨ fderiv ℝ V (horizontal x) = 0) :
    (fderiv ℝ (thicken V) x).det =
      Matrix.det (Matrix.of ![along (cos (x 0)) (sin (x 0)) (cos (x 1)) (sin (x 1)),
        around (cos (x 0)) (sin (x 0)) (cos (x 1)) (sin (x 1)), V (horizontal x)])ᵀ := by
  have h := ((hasFDerivAt_tube (horizontal x)).comp x horizontal.hasFDerivAt).add
    ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.smul
      (((hV.differentiable (by simp)) (horizontal x)).hasFDerivAt.comp x horizontal.hasFDerivAt))
  rw [(show HasFDerivAt (thicken V) _ x from h).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [horizontal_apply] at hx
  rcases hx with hx | hx <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, hx]

/-- The radial field is transverse to the tube, with the sign of the vertical one on the
circles. -/
theorem det_inward_pos (p : ℝ × ℝ) :
    0 < Matrix.det (Matrix.of ![along (cos p.1) (sin p.1) (cos p.2) (sin p.2),
        around (cos p.1) (sin p.1) (cos p.2) (sin p.2), inward p])ᵀ := by
  have h := cos_sq_add_sin_sq p.1
  have H := cos_sq_add_sin_sq p.2
  simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply, along, around, inward,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  generalize cos p.1 = c, sin p.1 = s, cos p.2 = C, sin p.2 = W at *
  have hr := radius_pos h
  calc (0 : ℝ) < radius s * (10 * (s ^ 4 + c ^ 2) +
        radius s * (-(C * s * (s ^ 2 + 2 * c ^ 2)) - W * s ^ 2)) := by
        refine mul_pos hr ?_
        have hq : 3 / 4 ≤ s ^ 4 + c ^ 2 := by nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]
        have hs : s ≤ 1 ∧ -1 ≤ s := ⟨by nlinarith, by nlinarith⟩
        have hC : |C * s * (s ^ 2 + 2 * c ^ 2)| ≤ 2 := by
          have : |C * s| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 + 2 * c ^ 2)]
          nlinarith [abs_nonneg (C * s)]
        have hW : |W * s ^ 2| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
          have : |W| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
          nlinarith [abs_nonneg W]
        have hr2 : radius s ≤ 3 / 2 := by unfold radius; linarith
        obtain ⟨hC1, hC2⟩ := abs_le.1 hC
        obtain ⟨hW1, hW2⟩ := abs_le.1 hW
        nlinarith
    _ = _ := by
        unfold radius
        grind

/-- The wrapping of space round an axis, periodic in the height. -/
def wrap (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![exp (y 0) * cos (y 2), exp (y 0) * sin (y 2), -y 1]

theorem contDiff_wrap : ContDiff ℝ ∞ wrap := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [wrap] <;> fun_prop

theorem det_fderiv_wrap_pos (y : Fin 3 → ℝ) : 0 < (fderiv ℝ wrap y).det := by
  have hp : ∀ i, HasFDerivAt (fun z : Fin 3 → ℝ => z i)
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) y :=
    fun i => (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt wrap (ContinuousLinearMap.pi (φ := fun _ : Fin 3 => ℝ)
      ![exp (y 0) • (-sin (y 2) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)) +
          cos (y 2) • exp (y 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ),
        exp (y 0) • (cos (y 2) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)) +
          sin (y 2) • exp (y 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ),
        -(ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ)]) y := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hp 0).exp.mul (hp 2).cos
    · exact (hp 0).exp.mul (hp 2).sin
    · exact (hp 1).neg
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply]
  nlinarith [sin_sq_add_cos_sq (y 2), exp_pos (y 0), mul_pos (exp_pos (y 0)) (exp_pos (y 0))]

theorem det_fderiv_wrap_comp {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ (wrap ∘ f) x).det = (fderiv ℝ wrap (f x)).det * (fderiv ℝ f x).det := by
  rw [fderiv_comp x (contDiff_wrap.differentiable (by simp) _) hf]
  exact LinearMap.det_comp _ _

/-- The wrapping forgets whole turns of the height. -/
theorem wrap_add_period (y : Fin 3 → ℝ) (k : ℤ) :
    wrap (y + Pi.single 2 (k * (2 * π))) = wrap y := by
  simp [wrap]

/-- Along the vertical field the Jacobian is that of the projection. -/
theorem det_vertical (c s C W : ℝ) :
    Matrix.det (Matrix.of ![along c s C W, around c s C W, Pi.single 2 1])ᵀ =
      planeJacobian c s C W := by
  simp [Matrix.det_transpose, Matrix.det_fin_three, planeJacobian]

/-- Two periods leave the transverse field unchanged. -/
theorem field_add_period (ε : ℝ) (p : ℝ × ℝ) (m n : ℤ) :
    field ε (p.1 + m * (2 * π), p.2 + n * (2 * π)) = field ε p := by
  simp [field, (tube_add_period p m n).2]

/-- The thickening along the transverse field is a local diffeomorphism near height zero. -/
theorem exists_det_fderiv_thicken_pos {ε : ℝ} (hε : 0 < ε)
    (hJ : ∀ c s C W : ℝ, c ^ 2 + s ^ 2 = 1 → C ^ 2 + W ^ 2 = 1 → (1 - c) * (1 - C) < 2 * ε →
      0 < planeJacobian c s C W) :
    ∃ δ, 0 < δ ∧ δ < π ∧
      ∀ x : Fin 3 → ℝ, |x 2| < δ → 0 < (fderiv ℝ (thicken (field ε)) x).det := by
  let d : (Fin 3 → ℝ) → ℝ := fun x => (fderiv ℝ (thicken (field ε)) x).det
  have hd : Continuous d := ContinuousLinearMap.continuous_det.comp
    ((contDiff_thicken (contDiff_field ε)).continuous_fderiv (by simp))
  have h0 : ∀ x : Fin 3 → ℝ, x 2 = 0 → 0 < d x := fun x hx => by
    simp only [d]
    rw [det_fderiv_thicken (contDiff_field ε) x (Or.inl hx), Matrix.det_transpose]
    simp only [field, horizontal_apply]
    set σ := smoothTransition (((1 - cos (x 0)) * (1 - cos (x 1)) - ε) / ε) with hσ
    have hA := det_inward_pos (x 0, x 1)
    have hA' : 0 ≤ σ := smoothTransition.nonneg _
    have hB : σ ≤ 1 := smoothTransition.le_one _
    have e := det_vertical (cos (x 0)) (sin (x 0)) (cos (x 1)) (sin (x 1))
    simp only [Matrix.det_transpose] at hA e
    have lin : ∀ a b v w : Fin 3 → ℝ, ∀ r q : ℝ,
        Matrix.det (Matrix.of ![a, b, r • v + q • w]) =
          r * Matrix.det (Matrix.of ![a, b, v]) + q * Matrix.det (Matrix.of ![a, b, w]) :=
      fun a b v w r q => by simp [Matrix.det_fin_three]; ring
    rw [lin, e]
    rcases hB.lt_or_eq with h1 | h1
    · refine add_pos_of_nonneg_of_pos (mul_nonneg hA' hA.le) (mul_pos (by linarith)
        (hJ _ _ _ _ (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) ?_))
      by_contra hle
      refine h1.ne (smoothTransition.one_of_one_le ?_)
      rw [le_div_iff₀ hε]
      linarith [not_lt.1 hle]
    · rw [h1]
      linarith
  let B : Set (Fin 3 → ℝ) := Icc 0 ![2 * π, 2 * π, 0]
  have hB : B ⊆ d ⁻¹' Ioi 0 := fun x hx => h0 x (le_antisymm (hx.2 2) (hx.1 2))
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc : IsCompact B).exists_thickening_subset_open
    (isOpen_Ioi.preimage hd) hB
  refine ⟨min δ 1, lt_min hδ one_pos, (min_le_right _ _).trans_lt (by linarith [two_le_pi]),
    fun x hx => ?_⟩
  let a : Fin 3 → ℝ := ![toIcoDiv two_pi_pos 0 (x 0) * (2 * π),
    toIcoDiv two_pi_pos 0 (x 1) * (2 * π), 0]
  have hper : ∀ y, thicken (field ε) (y + -a) = thicken (field ε) y := fun y => by
    have h := tube_add_period (y 0, y 1) (-toIcoDiv two_pi_pos 0 (x 0))
      (-toIcoDiv two_pi_pos 0 (x 1))
    have h' := field_add_period ε (y 0, y 1) (-toIcoDiv two_pi_pos 0 (x 0))
      (-toIcoDiv two_pi_pos 0 (x 1))
    simp only [Int.cast_neg, neg_mul] at h h'
    simp only [thicken, horizontal_apply, Pi.add_apply, Pi.neg_apply, a, cons_val, neg_zero,
      add_zero, h.1, h']
  have e : fderiv ℝ (thicken (field ε)) (x + -a) = fderiv ℝ (thicken (field ε)) x := by
    rw [← fderiv_comp_add_right, funext hper]
  rw [← e]
  refine hsub (Metric.mem_thickening_iff.2 ⟨![(x + -a) 0, (x + -a) 1, 0], ?_, ?_⟩)
  · have hx0 := toIcoMod_mem_Ico two_pi_pos 0 (x 0)
    have hx1 := toIcoMod_mem_Ico two_pi_pos 0 (x 1)
    simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at hx0 hx1
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, a]
    simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]
  · rw [dist_pi_lt_iff hδ]
    intro i
    fin_cases i <;> simp [a, hδ]
    exact hx.trans_le (min_le_left _ _)

/-- The immersion of the three-torus without a cube, in angles. -/
def immersion (ε : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if (1 - cos (x 0)) * (1 - cos (x 1)) < ε then wrap (thicken (fun _ => Pi.single 2 1) x)
  else wrap (thicken (field ε) ![x 0, x 1, toIocMod two_pi_pos (-π) (x 2)])

theorem immersion_add_period (ε : ℝ) (x : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    immersion ε (x + fun i => k i * (2 * π)) = immersion ε x := by
  have h := tube_add_period (x 0, x 1) (k 0) (k 1)
  have h' := field_add_period ε (x 0, x 1) (k 0) (k 1)
  simp only [immersion, Pi.add_apply, cos_add_int_mul_two_pi]
  split_ifs
  · rw [← wrap_add_period (thicken (fun _ => Pi.single 2 1) x) (k 2)]
    congr 1
    funext i
    fin_cases i <;> simp [thicken, h.1]
    ring
  · congr 1
    have e : toIocMod two_pi_pos (-π) (x 2 + k 2 * (2 * π)) =
        toIocMod two_pi_pos (-π) (x 2) := by
      rw [← zsmul_eq_mul]
      exact toIocMod_add_zsmul _ _ _ _
    simp [thicken, h.1, h', e]

/-- Near height zero modulo turns the immersion is the thickening along the transverse field. -/
theorem immersion_eq {ε : ℝ} (hε : 0 < ε) {x : Fin 3 → ℝ} {k : ℤ}
    (hx : x 2 - k * (2 * π) ∈ Ioc (-π) π) :
    immersion ε x = wrap (thicken (field ε) (x + Pi.single 2 (-(k * (2 * π))))) := by
  unfold immersion
  split_ifs with h
  · conv_rhs => rw [← wrap_add_period _ k]
    congr 1
    have e : smoothTransition (((1 - cos (x 0)) * (1 - cos (x 1)) - ε) / ε) = 0 :=
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    funext i
    fin_cases i <;> simp [thicken, field, e]
    ring
  · congr 2
    have e : toIocMod two_pi_pos (-π) (x 2) = x 2 - k * (2 * π) :=
      (toIocMod_eq_iff two_pi_pos).2 ⟨by
        rwa [show -π + 2 * π = π by ring], k, by rw [zsmul_eq_mul]; ring⟩
    funext i
    fin_cases i <;> simp [e, sub_eq_add_neg]

/-- The immersion is smooth with positive Jacobian near a point of the neighbourhood of the
coordinate planes. -/
theorem immersion_regular {ε δ : ℝ} (hε : 0 < ε)
    (hJ : ∀ c s C W : ℝ, c ^ 2 + s ^ 2 = 1 → C ^ 2 + W ^ 2 = 1 → (1 - c) * (1 - C) < 2 * ε →
      0 < planeJacobian c s C W)
    (hδ : 0 < δ) (hδπ : δ < π)
    (hthick : ∀ x : Fin 3 → ℝ, |x 2| < δ → 0 < (fderiv ℝ (thicken (field ε)) x).det)
    {x : Fin 3 → ℝ}
    (hx : (1 - cos (x 0)) * (1 - cos (x 1)) * (1 - cos (x 2)) < ε * (1 - cos δ)) :
    ContDiffAt ℝ ∞ (immersion ε) x ∧ 0 < (fderiv ℝ (immersion ε) x).det := by
  by_cases h : (1 - cos (x 0)) * (1 - cos (x 1)) < ε
  · have heq : immersion ε =ᶠ[nhds x] wrap ∘ thicken fun _ => Pi.single 2 1 :=
      Filter.eventually_of_mem ((isOpen_lt (f := fun y : Fin 3 → ℝ =>
        (1 - cos (y 0)) * (1 - cos (y 1))) (by fun_prop) continuous_const).mem_nhds h)
        fun y hy => if_pos hy
    have hF := contDiff_thicken (V := fun _ => Pi.single 2 1) contDiff_const
    refine ⟨(contDiff_wrap.comp hF).contDiffAt.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq, det_fderiv_wrap_comp (hF.differentiable (by simp) x)]
    refine mul_pos (det_fderiv_wrap_pos _) ?_
    rw [det_fderiv_thicken contDiff_const x (Or.inr (by simp)), det_vertical]
    exact hJ _ _ _ _ (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) (by linarith)
  · set w := toIocMod two_pi_pos (-π) (x 2) with hw
    have hmem : w ∈ Ioc (-π) π := by
      have := toIocMod_mem_Ioc two_pi_pos (-π) (x 2)
      rwa [show -π + 2 * π = π by ring] at this
    obtain ⟨-, k, hk⟩ := (toIocMod_eq_iff two_pi_pos).1 hw.symm
    have hwk : w = x 2 - k * (2 * π) := by rw [hk, zsmul_eq_mul]; ring
    have hwδ : |w| < δ := by
      by_contra hle
      have h1 : cos (x 2) ≤ cos δ := by
        rw [show x 2 = w + k * (2 * π) by linarith, cos_add_int_mul_two_pi, ← cos_abs w]
        exact cos_le_cos_of_nonneg_of_le_pi hδ.le (abs_le.2 ⟨hmem.1.le, hmem.2⟩) (not_lt.1 hle)
      refine absurd hx (not_lt.2 ?_)
      exact mul_le_mul (not_lt.1 h) (by linarith) (by linarith [cos_le_one δ])
        (mul_nonneg (by linarith [cos_le_one (x 0)]) (by linarith [cos_le_one (x 1)]))
    let a : Fin 3 → ℝ := Pi.single 2 (-(k * (2 * π)))
    have heq : immersion ε =ᶠ[nhds x] fun y => (wrap ∘ thicken (field ε)) (y + a) := by
      refine Filter.eventually_of_mem ((isOpen_lt (by fun_prop : Continuous fun y : Fin 3 → ℝ =>
        |y 2 - k * (2 * π)|) continuous_const).mem_nhds (hwk ▸ hwδ)) fun y hy => ?_
      have hy' := abs_lt.1 (show |y 2 - k * (2 * π)| < δ from hy)
      exact immersion_eq hε ⟨by linarith, by linarith⟩
    have hF := contDiff_thicken (contDiff_field ε)
    refine ⟨((contDiff_wrap.comp hF).comp (contDiff_id.add contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq, fderiv_comp_add_right, det_fderiv_wrap_comp (hF.differentiable (by simp) _)]
    refine mul_pos (det_fderiv_wrap_pos _) (hthick _ ?_)
    simpa [a, hwk, sub_eq_add_neg] using hwδ

/-- A map read in turns in place of angles. -/
theorem det_fderiv_comp_smul {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ} (r : ℝ)
    (hf : DifferentiableAt ℝ f (r • x)) :
    (fderiv ℝ (fun y => f (r • y)) x).det = (fderiv ℝ f (r • x)).det * r ^ 3 := by
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => r • y)
      (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x := (hasFDerivAt_id x).const_smul r
  rw [show fderiv ℝ (fun y => f (r • y)) x = _ from (hf.hasFDerivAt.comp x h).fderiv,
    ContinuousLinearMap.det, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  simp

/-- An immersion of the three-torus without a cube in space: a periodic map with positive Jacobian
on a periodic neighbourhood of the coordinate planes. -/
theorem exists_periodic_immersion_space :
    ∃ ε, 0 < ε ∧ ∃ G : (Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ (x : Fin 3 → ℝ) (k : Fin 3 → ℤ), G (x + fun i => (k i : ℝ)) = G x) ∧
      ContDiffOn ℝ ∞ G {x | ∏ i, (1 - cos (2 * π * x i)) < ε} ∧
      ∀ x ∈ {x : Fin 3 → ℝ | ∏ i, (1 - cos (2 * π * x i)) < ε}, 0 < (fderiv ℝ G x).det := by
  obtain ⟨e, he, hJ⟩ := exists_planeJacobian_pos
  have h2 : ∀ c s C W : ℝ, c ^ 2 + s ^ 2 = 1 → C ^ 2 + W ^ 2 = 1 →
      (1 - c) * (1 - C) < 2 * (e / 2) → 0 < planeJacobian c s C W :=
    fun c s C W h H hm => hJ c s C W h H (by linarith)
  obtain ⟨δ, hδ, hδπ, hthick⟩ := exists_det_fderiv_thicken_pos (half_pos he) h2
  have hcos : cos δ < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.le hδ
  refine ⟨e / 2 * (1 - cos δ), mul_pos (half_pos he) (by linarith),
    fun x => immersion (e / 2) ((2 * π) • x), fun x k => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show immersion _ _ = immersion _ _
    rw [← immersion_add_period (e / 2) ((2 * π) • x) k]
    congr 1
    funext i
    simp
    ring
  · have h := immersion_regular (half_pos he) h2 hδ hδπ hthick (x := (2 * π) • x)
      (by simpa [Fin.prod_univ_three] using hx)
    exact (h.1.comp x (contDiff_id.const_smul (2 * π)).contDiffAt).contDiffWithinAt
  · have h := immersion_regular (half_pos he) h2 hδ hδπ hthick (x := (2 * π) • x)
      (by simpa [Fin.prod_univ_three] using hx)
    rw [det_fderiv_comp_smul _ (h.1.differentiableAt (by simp))]
    exact mul_pos h.2 (by positivity)

section Euclidean

variable {n : ℕ}

/-- The integer translation of Euclidean space by a vector of integers. -/
def latticeVec (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (k i : ℝ)

@[simp]
theorem latticeVec_apply (k : Fin n → ℤ) (i : Fin n) : latticeVec k i = k i :=
  rfl

/-- The periodic neighbourhood of the coordinate hyperplanes of margin `ε`. -/
def planesNhd (n : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∏ i, (1 - cos (2 * π * x i)) < ε}

theorem isOpen_planesNhd (ε : ℝ) : IsOpen (planesNhd n ε) :=
  isOpen_lt (by fun_prop) continuous_const

theorem mem_planesNhd_of_apply_eq {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (k : ℤ) (hi : x i = k) : x ∈ planesNhd n ε := by
  refine lt_of_eq_of_lt (Finset.prod_eq_zero (Finset.mem_univ i) ?_) hε
  rw [hi, show 2 * π * (k : ℝ) = k * (2 * π) by ring, cos_int_mul_two_pi, sub_self]

/-- A periodic map of coordinates with positive Jacobian, read in Euclidean space, is a periodic
local diffeomorphism. -/
theorem exists_periodic_localDiffeomorph {ε : ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hper : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ), G (x + fun i => (k i : ℝ)) = G x)
    (hsm : ContDiffOn ℝ ∞ G {x | ∏ i, (1 - cos (2 * π * x i)) < ε})
    (hdet : ∀ x ∈ {x : Fin n → ℝ | ∏ i, (1 - cos (2 * π * x i)) < ε},
      0 < (fderiv ℝ G x).det) :
    ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ x k, F (x + latticeVec k) = F x) ∧
      ∀ x ∈ planesNhd n ε, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ F x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  refine ⟨fun x => e.symm (G (e x)), fun x k => ?_, fun x hx => ?_⟩
  · simp only [map_add]
    exact congrArg e.symm (hper _ k)
  have hU : IsOpen (planesNhd n ε) := isOpen_planesNhd ε
  have hF : ContDiffOn ℝ ∞ (fun x => e.symm (G (e x))) (planesNhd n ε) :=
    e.symm.contDiff.comp_contDiffOn (hsm.comp e.contDiff.contDiffOn fun y hy => hy)
  refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv hU hF.contMDiffOn hx ?_
  have hd : DifferentiableAt ℝ G (e x) :=
    (hsm.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hx)).differentiableAt
      (by simp)
  rw [mfderiv_eq_fderiv, show fderiv ℝ (fun x => e.symm (G (e x))) x = _ from
    (e.symm.hasFDerivAt.comp x (hd.hasFDerivAt.comp x e.hasFDerivAt)).fderiv]
  have hG : Function.Bijective (fderiv ℝ G (e x)) := by
    have hu : IsUnit (LinearMap.det (fderiv ℝ G (e x)).toLinearMap) :=
      isUnit_iff_ne_zero.2 (hdet _ hx).ne'
    exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hu)
  exact e.symm.bijective.comp (hG.comp e.bijective)

/-- A periodic local diffeomorphism of space along a neighbourhood of the coordinate planes: an
immersion of the three-torus without a cube. -/
theorem exists_periodic_localDiffeomorph_space :
    ∃ ε, 0 < ε ∧ ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ x k, F (x + latticeVec k) = F x) ∧
      ∀ x ∈ planesNhd 3 ε, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x :=
  let ⟨ε, hε, _, hper, hsm, hdet⟩ := exists_periodic_immersion_space
  ⟨ε, hε, exists_periodic_localDiffeomorph hper hsm hdet⟩

end Euclidean

end Canon.Smoothing

end
