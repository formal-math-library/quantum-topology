/-
Surgery on a torus knot next to the slope of the Clifford torus gives a lens space.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensGluing

/-!
# The lens space surgeries on a torus knot

The shift of the twisting map is homotopic on the meridian circle to `u ↦ u ^ m`, so the lens space
`L(|1 + m p q|, -m p²)` is the surgery of coefficient `1 / m` in the untwisted tube of `T(p, q)`.

## Main results

* `Manifold3.TorusKnotSurgery.isDehnSurgery_lensSpace`: that surgery.
* `Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace`: the surgery of coefficient `P / Q`
  with `|P - p q Q| = 1` in a zero-framed tube gives `L(|P|, Q p²)`.
-/

open Metric Real Complex Set Topology
open Knot.TorusKnotTube (eps bend tube)
open scoped Manifold

noncomputable section

namespace Manifold3.TorusKnotSurgery

variable {p q : ℤ} (hpq : Int.gcd p q = 1)

/-- A continuous angle on the meridian circle that winds once more with the weight. -/
def meridianAngle (p q : ℤ) (u : Circle) : ℝ :=
  if 0 ≤ (u : ℂ).re then
    Real.arcsin (u : ℂ).im + 2 * π * weight p q (rad p q * (u : ℂ).im)
  else π - Real.arcsin (u : ℂ).im

/-- The angle on the meridian circle is continuous. -/
theorem continuous_meridianAngle (p q : ℤ) : Continuous (meridianAngle p q) := by
  have him : Continuous fun u : Circle => (u : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine Continuous.if_le ((Real.continuous_arcsin.comp him).add (continuous_const.mul
    ((continuous_weight p q).comp (continuous_const.mul him))))
    (continuous_const.sub (Real.continuous_arcsin.comp him)) continuous_const
    (Complex.continuous_re.comp continuous_subtype_val) fun u hu => ?_
  have h1 := Complex.normSq_apply (u : ℂ)
  rw [Circle.normSq_coe, ← hu, mul_zero, zero_add] at h1
  have hr := rad_pos p q
  rcases mul_self_eq_one_iff.1 h1.symm with h | h
  · simp only [h, mul_one, Real.arcsin_one]
    rw [weight_of_le p q (by linarith)]
    ring
  · simp only [h, mul_neg, mul_one, Real.arcsin_neg_one]
    rw [weight_of_le_neg p q (by linarith)]
    ring

/-- On the right half circle the arcsine of the imaginary part is an angle of the point. -/
theorem exp_arcsin_im {u : Circle} (h : 0 ≤ (u : ℂ).re) :
    Circle.exp (Real.arcsin (u : ℂ).im) = u := by
  have h1 := Complex.normSq_apply (u : ℂ)
  rw [Circle.normSq_coe] at h1
  have h2 : |(u : ℂ).im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin (abs_le.1 h2).1 (abs_le.1 h2).2,
    show 1 - (u : ℂ).im ^ 2 = (u : ℂ).re ^ 2 by linarith, Real.sqrt_sq h]
  exact Complex.re_add_im _

/-- On the left half circle `π` minus the arcsine of the imaginary part is an angle of the point. -/
theorem exp_pi_sub_arcsin_im {u : Circle} (h : (u : ℂ).re ≤ 0) :
    Circle.exp (π - Real.arcsin (u : ℂ).im) = u := by
  have h1 := Complex.normSq_apply (u : ℂ)
  rw [Circle.normSq_coe] at h1
  have h2 : |(u : ℂ).im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_arcsin, Real.sin_arcsin (abs_le.1 h2).1 (abs_le.1 h2).2,
    show 1 - (u : ℂ).im ^ 2 = (u : ℂ).re ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_nonpos h,
    neg_neg]
  exact Complex.re_add_im _

/-- The representative of `exp (i δ)` is `δ` for `δ` in `(0, 2π]`. -/
theorem angleRep_exp {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 2 * π) : angleRep (Circle.exp δ) = δ := by
  have h : -((Circle.exp δ : Circle) : ℂ) = ((Circle.exp (δ - π) : Circle) : ℂ) := by
    simp only [Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one]
  rw [angleRep, h, Circle.arg_exp (by linarith) (by linarith)]
  ring

/-- The continuous part of the shift on the meridian circle. -/
def meridianLift (m p q : ℤ) (u : Circle) : ℝ :=
  -((m : ℝ) * ((p : ℝ) ^ 2 * (rad p q * (u : ℂ).re) +
    weight p q (rad p q * (u : ℂ).im) *
      -(((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (rad p q * (u : ℂ).re)) + meridianAngle p q u))

/-- The shift on the meridian circle is continuous. -/
theorem continuous_meridianLift (m p q : ℤ) : Continuous (meridianLift m p q) := by
  have hre : Continuous fun u : Circle => (u : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun u : Circle => (u : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  exact (continuous_const.mul (((continuous_const.mul (continuous_const.mul hre)).add
    (((continuous_weight p q).comp (continuous_const.mul him)).mul
      (continuous_const.mul (continuous_const.mul hre)).neg)).add
    (continuous_meridianAngle p q))).neg

/-- The boundary circle of the disc bends to the circle of the radius of the tube. -/
theorem bend_circle (p q : ℤ) (u : Circle) :
    bend p q 0 (0, (u : ℂ)) = ((rad p q : ℝ) : ℂ) * u := by
  simp only [bend, Knot.SphereTube.twist, Knot.SphereTube.rho, Int.cast_zero, zero_mul,
    Complex.exp_zero, one_mul, Circle.norm_coe, one_pow, rad]
  norm_num

include hpq in
/-- The shift and the winding `u ↦ u ^ m`. -/
theorem exp_tubeShift (m : ℤ) (u : Circle) :
    Circle.exp (tubeShift m p q u) = u ^ m * Circle.exp (meridianLift m p q u) := by
  obtain ⟨hre, him⟩ : (bend p q 0 (0, (u : ℂ))).re = rad p q * (u : ℂ).re ∧
      (bend p q 0 (0, (u : ℂ))).im = rad p q * (u : ℂ).im := by
    rw [bend_circle]
    exact ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩
  have hr := rad_pos p q
  have hK : ∀ c : ℝ, |c| ≤ rad p q → |((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * c| < π := fun c hc => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 := Knot.TorusKnotTube.eps_mul_lt_half p q
    have h2 : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * |c| ≤ ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * eps p q :=
      mul_le_mul_of_nonneg_left (hc.trans (rad_lt_eps p q).le) (by positivity)
    linarith [Real.pi_gt_d2]
  have hc := hK (rad p q * (u : ℂ).re) (by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ((Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le))
  set δ := -(((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (rad p q * (u : ℂ).re)) with hδ
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  rcases le_or_gt 0 (u : ℂ).re with hpos | hneg
  · have hδ0 : δ ≤ 0 := neg_nonpos.2 (mul_nonneg (by positivity) (mul_nonneg hr.le hpos))
    have hang : angleRep (Circle.exp δ) = δ + 2 * π := by
      rw [← angleRep_exp (δ := δ + 2 * π) (by linarith) (by linarith), Circle.exp_add_two_pi]
    rw [tubeShift, hre, him, hang, meridianLift, meridianAngle, if_pos hpos]
    rw [show u ^ m = Circle.exp (m * Real.arcsin (u : ℂ).im) by
      rw [← zsmul_eq_mul, Circle.exp_zsmul, exp_arcsin_im hpos], ← Circle.exp_add,
      Circle.exp_eq_exp, hδ]
    refine ⟨0, ?_⟩
    push_cast
    ring
  · have hδ0 : 0 < δ := by
      have hne : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
        rcases Knot.TorusKnotTube.ne_zero_or_ne_zero_of_gcd_eq_one hpq with h | h <;>
        · have : (0 : ℝ) < ((_ : ℤ) : ℝ) ^ 2 := pow_two_pos_of_ne_zero (Int.cast_ne_zero.2 h)
          positivity
      exact neg_pos.2 (mul_neg_of_pos_of_neg hne (mul_neg_of_pos_of_neg hr hneg))
    have hang := angleRep_exp hδ0 (by linarith)
    rw [tubeShift, hre, him, hang, meridianLift, meridianAngle, if_neg hneg.not_ge]
    rw [show u ^ m = Circle.exp (m * (π - Real.arcsin (u : ℂ).im)) by
      rw [← zsmul_eq_mul, Circle.exp_zsmul, exp_pi_sub_arcsin_im hneg.le], ← Circle.exp_add,
      Circle.exp_eq_exp, hδ]
    refine ⟨0, ?_⟩
    push_cast
    ring

/-- The lens space `L(|1 + m p q|, -m p²)` is the surgery of coefficient `1 / m` on `T(p, q)` in
its untwisted tube. -/
theorem isDehnSurgery_lensSpace (m : ℤ) (hN : 1 + m * p * q ≠ 0) :
    IsDehnSurgery (tube p q hpq 0) (fun _ => 1) (fun _ => m)
      (LensSpace (1 + m * p * q).natAbs (-(m * p * p))) := by
  set T := tube p q hpq 0
  set B := T.boundaryTorus 0
  have hmem : ∀ v : Circle, ∀ t : ℝ, T 0 (t, (v : ℂ)) ∈ B := fun v t =>
    T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe v⟩
  -- the torus in coordinates
  set S : Set T.exterior := Subtype.val ⁻¹' B
  set P : Circle × Circle → S := fun x =>
    ⟨⟨T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)), T.boundaryTorus_subset_exterior 0 (hmem _ _)⟩,
      hmem _ _⟩
  have hPc : Continuous P := by
    have h := (T.continuous_apply_int_mul_arg 0 1).comp
      (show Continuous fun x : Circle × Circle => (x.1, (x.2 : ℂ)) by fun_prop)
    exact ((h.congr fun x => by simp).subtype_mk _).subtype_mk _
  have hPb : Function.Bijective P := by
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) = T 0 (Complex.arg (y.1 : ℂ), (y.2 : ℂ)) :=
        congrArg (fun z : S => ((z : T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) h
      obtain ⟨-, h2, k, hk⟩ := T.injective h'
      refine Prod.ext ?_ (Circle.ext h2)
      rw [← Circle.exp_arg x.1, ← Circle.exp_arg y.1]
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    · rintro ⟨⟨y, hy⟩, ⟨t, w⟩, ⟨-, hw⟩, htw⟩
      refine ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext (Subtype.ext ?_)⟩
      exact (T.apply_arg_exp 0 t w).trans htw
  set e := hPc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P hPb)
  have hTP : ∀ t : ℝ, ∀ u : Circle,
      ((P (Circle.exp t, u) : T.exterior) : sphere _ _) = T 0 (t, (u : ℂ)) := fun t u =>
    T.apply_arg_exp 0 t u
  -- the filling along the shifted meridian
  obtain ⟨j, g, hg⟩ := exists_gluing_lensSpace hpq m hN
    (fun _ u => (P (Circle.exp (tubeShift m p q u), u) : T.exterior)) (fun _ u => hTP _ u)
  have h0 : IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i)
      (fun _ u => (P (Circle.exp (tubeShift m p q u), u) : T.exterior))
      (LensSpace (1 + m * p * q).natAbs (-(m * p * p))) :=
    hg.isDehnFilling_of_subset_boundary T.isTopologicalManifold_exterior
      fun _ _ hy => T.mem_boundary_exterior hy
  rw [isDehnSurgery_iff]
  -- the isotopy of the torus
  set K : ℝ → Circle × Circle → Circle × Circle :=
    fun τ x => (x.1 * Circle.exp (-(τ * meridianLift m p q x.2)), x.2) with hK
  have hKK : ∀ τ x, K (-τ) (K τ x) = x := fun τ x => by
    refine Prod.ext ?_ rfl
    simp only [K, mul_assoc, ← Circle.exp_add]
    rw [show -(τ * meridianLift m p q x.2) + -(-τ * meridianLift m p q x.2) = 0 by ring,
      Circle.exp_zero, mul_one]
  refine h0.of_isotopy (fun i x => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact e (K x.1 (e.symm x.2))) (fun i => ?_) (fun i τ => ?_) (fun i x => ?_) fun i u => ?_
  all_goals obtain rfl : i = 0 := Subsingleton.elim _ _
  · have hKc : Continuous fun y : unitInterval × (Circle × Circle) => K y.1 y.2 :=
      ((continuous_fst.comp continuous_snd).mul (Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul ((continuous_meridianLift m p q).comp
          (continuous_snd.comp continuous_snd))).neg)).prodMk (continuous_snd.comp continuous_snd)
    exact e.continuous.comp
      (hKc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · have hb : Function.Bijective (K (τ : ℝ)) :=
      Function.bijective_iff_has_inverse.2 ⟨K (-(τ : ℝ)), hKK _, fun x => by
        simpa using hKK (-(τ : ℝ)) x⟩
    exact e.bijective.comp (hb.comp e.symm.bijective)
  · simp [K]
  · refine ⟨e (Circle.exp (tubeShift m p q u), u), rfl, ?_⟩
    change ((e (K ((1 : unitInterval) : ℝ) (e.symm (e _))) : S) : T.exterior) = _
    rw [Homeomorph.symm_apply_apply]
    refine Subtype.ext ?_
    have hx : K ((1 : unitInterval) : ℝ) (Circle.exp (tubeShift m p q u), u) =
        (Circle.exp (m * Complex.arg (u : ℂ)), u) := by
      refine Prod.ext ?_ rfl
      simp only [K, Set.Icc.coe_one, one_mul]
      rw [exp_tubeShift hpq, Circle.exp_neg, mul_inv_cancel_right, ← zsmul_eq_mul,
        Circle.exp_zsmul, Circle.exp_arg]
    rw [hx]
    exact (hTP _ u).trans (by simp [tubeCurve])

/-- The surgery of coefficient `P / Q` on `T(p, q)` in a zero-framed tube, with `|P - p q Q| = 1`,
is the lens space `L(|P|, Q p²)`. -/
theorem nonempty_homeomorph_lensSpace {T : Knot.Tube (Knot.torusKnot p q hpq)}
    (hT : T.IsZeroFramed) (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {P Q : ℤ} (hd : |p * q * Q - P| = 1) (hP : P ≠ 0) {W : Type*} [TopologicalSpace W]
    (hW : IsDehnSurgery T (fun _ => P) (fun _ => Q) W) :
    Nonempty (W ≃ₜ LensSpace P.natAbs (Q * p ^ 2)) := by
  have h1 := isDehnSurgery_tube_zero hT hTo hW
  rcases abs_eq (zero_le_one) |>.1 hd with hd | hd
  · have hN : 1 + -Q * p * q = -P := by linarith
    have h2 : IsDehnSurgery (tube p q hpq 0) (fun _ => 1) (fun _ => -Q) W :=
      h1.of_neg fun _ => Or.inr ⟨by linarith, rfl⟩
    obtain ⟨e⟩ := h2.nonempty_homeomorph
      (isDehnSurgery_lensSpace hpq (-Q) (by rw [hN]; exact neg_ne_zero.2 hP))
    have hn : (1 + -Q * p * q).natAbs = P.natAbs := by rw [hN, Int.natAbs_neg]
    rw [hn, show -(-Q * p * p) = Q * p ^ 2 by ring] at e
    exact ⟨e⟩
  · have hN : 1 + Q * p * q = P := by linarith
    have h2 : IsDehnSurgery (tube p q hpq 0) (fun _ => 1) (fun _ => Q) W := by
      rwa [show P - p * q * Q = 1 by linarith] at h1
    obtain ⟨e⟩ := h2.nonempty_homeomorph (isDehnSurgery_lensSpace hpq Q (hN ▸ hP))
    rw [hN] at e
    obtain ⟨f, -⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg
      (f := LensSpace.mk P.natAbs (-(Q * p * p))) (g := LensSpace.mk P.natAbs (Q * p ^ 2))
      isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
      (Circle.exp_two_pi_div_pow_self _) (LensSpace.mk_eq_mk_iff _ _) (LensSpace.mk_eq_mk_iff _ _)
      (by rw [show -(-(Q * p * p)) = Q * p ^ 2 by ring])
    exact ⟨e.trans f⟩

end Manifold3.TorusKnotSurgery
