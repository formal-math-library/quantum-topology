/-
Disjoint tubes of the unknot and of its axis in the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece

/-!
# Tubes of the unknot and of its axis

The standard coordinates of the sphere less the unknot and its axis are the torus times the
line, and exchanging the two complex coordinates reverses the line.  A narrow tube of the unknot
lies over a ray of the line, and so does its image under the exchange, a tube of the axis.

## Main definitions

* `SeibergWitten.TorsionSide.Unknot.narrowTube`: a tube of the unknot, of the points with
  `‖w‖ < ‖z‖ / 2` in complex coordinates `(z, w)`.
* `SeibergWitten.TorsionSide.Unknot.exchange`: the exchange of `z` and `w`.
* `SeibergWitten.TorsionSide.Unknot.height`: the line coordinate over the narrow tube.

## Main results

* `SeibergWitten.TorsionSide.Unknot.exists_tubeMap_eq`: the standard tube fills all but the axis.
* `SeibergWitten.TorsionSide.Unknot.exchange_punctMap`: the exchange reverses the line.
-/

open scoped Manifold ContDiff
open Set Metric Knot Knot.SphereTube

noncomputable section

namespace SeibergWitten.TorsionSide.Unknot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The three-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The exchange of the two complex coordinates of the three-sphere. -/
def exchange : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := Manifold.sphereEquiv Manifold.swapPairs
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top

theorem coe_exchange (x : S3) :
    (exchange x : EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs x :=
  rfl

theorem zCoord_exchange (x : S3) :
    zCoord (exchange x : EuclideanSpace ℝ (Fin 4)) = wCoord x := by
  simp [coe_exchange, zCoord, wCoord, Manifold.swapPairs_apply]

theorem wCoord_exchange (x : S3) :
    wCoord (exchange x : EuclideanSpace ℝ (Fin 4)) = zCoord x := by
  simp [coe_exchange, zCoord, wCoord, Manifold.swapPairs_apply]

theorem exchange_exchange (x : S3) : exchange (exchange x) = x :=
  Subtype.ext <| by
    rw [coe_exchange, coe_exchange, Manifold.swapPairs_apply, Manifold.swapPairs_apply]
    ext i
    fin_cases i <;> simp

/-- The complex coordinates of a point of the sphere. -/
theorem norm_sq_add_norm_sq (x : S3) :
    ‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [zCoord, wCoord, Complex.sq_norm, Complex.normSq_apply]
  linarith

/-- A point is determined by its complex coordinates. -/
theorem ext_coord {x y : S3} (hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) = zCoord y)
    (hw : wCoord (x : EuclideanSpace ℝ (Fin 4)) = wCoord y) : x = y := by
  refine Subtype.ext (euclidean_four_ext_iff.2 ⟨?_, ?_, ?_, ?_⟩)
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

/-- The first coordinate of a point of the standard tube. -/
theorem zCoord_tubeMap (t : ℝ) (v : ℂ) :
    zCoord (tubeMap 0 (t, v) : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 + ‖v‖ ^ 2))⁻¹ : ℝ) * Complex.exp (t * Complex.I) :=
  zCoord_tubeFun 0 (t, v)

/-- The second coordinate of a point of the standard tube. -/
theorem wCoord_tubeMap (t : ℝ) (v : ℂ) :
    wCoord (tubeMap 0 (t, v) : EuclideanSpace ℝ (Fin 4)) = ((√(1 + ‖v‖ ^ 2))⁻¹ : ℝ) * v :=
  (wCoord_tubeFun 0 (t, v)).trans (by simp [SphereTube.twist, rho])

theorem zCoord_tubeMap_ne_zero (t : ℝ) (v : ℂ) :
    zCoord (tubeMap 0 (t, v) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  rw [zCoord_tubeMap]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)

/-- **The standard tube fills the sphere less the axis.** -/
theorem exists_tubeMap_eq {x : S3} (hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    ∃ t v, tubeMap 0 (t, v) = x := by
  set z := zCoord (x : EuclideanSpace ℝ (Fin 4))
  set w := wCoord (x : EuclideanSpace ℝ (Fin 4))
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr : √(1 + ‖((‖z‖⁻¹ : ℝ) : ℂ) * w‖ ^ 2) = ‖z‖⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_mul, Complex.norm_real,
      norm_inv, norm_norm]
    field_simp
    linear_combination norm_sq_add_norm_sq x
  refine ⟨Complex.arg z, ((‖z‖⁻¹ : ℝ) : ℂ) * w, ext_coord ?_ ?_⟩
  · rw [zCoord_tubeMap, hr, inv_inv]
    exact Complex.norm_mul_exp_arg_mul_I z
  · rw [wCoord_tubeMap, hr, inv_inv, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

/-! ### The line -/

/-- The point of the sphere over a point of the torus times the line. -/
abbrev linePoint (p : Torus × ℝ) : S3 :=
  punctMap (tube 0) 0 p

/-- The coordinates of a point over the line. -/
theorem zCoord_punctMap (a b : Circle) (s : ℝ) :
    zCoord (linePoint ((a, b), s) : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 + Real.exp (-s) ^ 2))⁻¹ : ℝ) * (a : ℂ) := by
  refine (zCoord_tubeMap _ _).trans ?_
  rw [norm_exp_smul]
  congr 1
  conv_rhs => rw [← Circle.exp_arg a, Circle.coe_exp]

theorem wCoord_punctMap (a b : Circle) (s : ℝ) :
    wCoord (linePoint ((a, b), s) : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 + Real.exp (-s) ^ 2))⁻¹ * Real.exp (-s) : ℝ) * (b : ℂ) := by
  refine (wCoord_tubeMap _ _).trans ?_
  rw [norm_exp_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

theorem zCoord_punctMap_ne_zero (p : Torus × ℝ) :
    zCoord (linePoint p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  obtain ⟨⟨a, b⟩, s⟩ := p
  rw [zCoord_punctMap]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero a)

theorem wCoord_punctMap_ne_zero (p : Torus × ℝ) :
    wCoord (linePoint p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  obtain ⟨⟨a, b⟩, s⟩ := p
  rw [wCoord_punctMap]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero b)

/-- The points over the line are those off the unknot and its axis. -/
theorem exists_punctMap_eq {x : S3} (hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0)
    (hw : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    ∃ p, linePoint p = x := by
  obtain ⟨t, v, rfl⟩ := exists_tubeMap_eq hz
  have hv : v ≠ 0 := fun h => hw (by rw [wCoord_tubeMap, h, mul_zero])
  obtain ⟨p, -, hp⟩ := (image_punctMap (tube 0) 0 fun _ => True).ge
    ⟨(t, v), ⟨hv, trivial⟩, rfl⟩
  exact ⟨p, hp⟩

private theorem sqrt_exp_neg (s : ℝ) :
    √(1 + Real.exp (-(-s)) ^ 2) = Real.exp s * √(1 + Real.exp (-s) ^ 2) := by
  have h : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← Real.sqrt_sq (Real.exp_pos s).le, ← Real.sqrt_mul (sq_nonneg _), neg_neg, mul_add, mul_one, ← mul_pow, h, one_pow, add_comm]

/-- **The exchange reverses the line** and exchanges the circles. -/
theorem exchange_punctMap (a b : Circle) (s : ℝ) :
    exchange (linePoint ((a, b), s)) = linePoint ((b, a), -s) := by
  refine ext_coord ?_ ?_
  · rw [zCoord_exchange, wCoord_punctMap, zCoord_punctMap, sqrt_exp_neg, Real.exp_neg]
    congr 2
    field_simp
  · rw [wCoord_exchange, wCoord_punctMap, zCoord_punctMap, sqrt_exp_neg, neg_neg]
    congr 2
    field_simp

/-! ### The narrow tube -/

/-- A narrow tube of the unknot. -/
def narrowTube : Tube Knot.unknot.toSphere where
  toFun _ p := tubeMap 0 (p.1, radialShrink 4 p.2)
  contMDiff' _ := contMDiff_codRestrict
    ((contDiff_tubeFun 0).comp (contDiff_fst.prodMk
      (contDiff_radialShrink contDiff_const contDiff_snd fun _ => (by norm_num : (0 : ℝ) ≤ 4))))
    fun _ => tubeFun_mem_sphere 0 _
  periodic' _ t w := tubeMap_add_two_pi 0 t _
  mfderiv_injective' _ p := mfderiv_codRestrict_injective
    ((contDiff_tubeFun 0).comp (contDiff_fst.prodMk
      (contDiff_radialShrink contDiff_const contDiff_snd fun _ => (by norm_num : (0 : ℝ) ≤ 4))))
    (fun _ => tubeFun_mem_sphere 0 _) p <| by
    rw [show (tubeFun 0 ∘ fun x : ℝ × ℂ => (x.1, radialShrink 4 x.2)) =
        fun x => tubeFun 0 (x.1, radialShrink 4 x.2) from rfl]
    rw [fderiv_fun_comp p ((contDiff_tubeFun 0).differentiable (by simp) _)
      ((contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd
        fun _ => (by norm_num : (0 : ℝ) ≤ 4))).differentiable (by simp) p)]
    exact (fderiv_tubeFun_injective 0 _).comp
      (fderiv_prod_radialShrink_injective (by norm_num) p)
  injective' _ _ s t w w' h := by
    obtain ⟨h₂, h₁⟩ := tubeMap_injective 0 h
    exact ⟨Subsingleton.elim _ _, radialShrink_injective (by norm_num) h₂, h₁⟩
  core' i t := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [radialShrink_zero, ← greatCircle_eq_unknot_toSphere]
    rfl

theorem narrowTube_apply (i : Fin 1) (p : ℝ × ℂ) :
    narrowTube i p = tubeMap 0 (p.1, radialShrink 4 p.2) :=
  rfl

/-- The narrow tube preserves orientation. -/
theorem preservesOrientation_narrowTube :
    narrowTube.PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i => ⟨(0, 0), ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hsh : HasFDerivAt (radialShrink 4) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : HasFDerivAt (fun w : ℂ => (√(1 + 4 * Complex.normSq w))⁻¹) _ 0 :=
      ((((contDiff_const.add (contDiff_const.mul contDiff_normSq)).sqrt fun w : ℂ =>
        (by have := Complex.normSq_nonneg w; positivity : (1 + 4 * Complex.normSq w) ≠ 0)).inv
          fun w => (by have := Complex.normSq_nonneg w; positivity :
            √(1 + 4 * Complex.normSq w) ≠ 0)).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        0).hasFDerivAt
    refine (hc.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hΦ : HasFDerivAt (fun x : ℝ × ℂ => (x.1, radialShrink 4 x.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0, 0) := by
    have hsh' : HasFDerivAt (fun x : ℝ × ℂ => radialShrink 4 x.2)
        ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, 0) :=
      HasFDerivAt.comp (f := (Prod.snd : ℝ × ℂ → ℂ)) ((0 : ℝ), (0 : ℂ)) hsh hasFDerivAt_snd
    refine (hasFDerivAt_fst.prodMk hsh').congr_fderiv ?_
    ext <;> simp
  have hF : HasFDerivAt (fun x : ℝ × ℂ => (narrowTube 0 x : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (tubeFun 0) (0, 0)) (0, 0) := by
    have h0 : HasFDerivAt (tubeFun 0) (fderiv ℝ (tubeFun 0) (0, 0))
        ((fun x : ℝ × ℂ => (x.1, radialShrink 4 x.2)) (0, 0)) := by
      rw [show (fun x : ℝ × ℂ => (x.1, radialShrink 4 x.2)) (0, 0) = (0, 0) by simp]
      exact ((contDiff_tubeFun 0).differentiable (by simp) _).hasFDerivAt
    exact (h0.comp ((0 : ℝ), (0 : ℂ)) hΦ).congr_fderiv (ContinuousLinearMap.comp_id _)
  rw [hF.fderiv, narrowTube_apply, radialShrink_zero]
  exact frameDet_tube_pos 0 0 (0, 0)

/-- The line coordinate over the narrow tube. -/
def height (t : ℝ) : ℝ :=
  t + Real.log (1 + 4 * Real.exp (-t) ^ 2) / 2

theorem exp_neg_height (t : ℝ) :
    Real.exp (-height t) = (√(1 + 4 * Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t) := by
  have hA : 0 < 1 + 4 * Real.exp (-t) ^ 2 := by positivity
  rw [height, neg_add, Real.exp_add, Real.exp_neg (_ / 2), Real.exp_half, Real.exp_log hA,
    mul_comm]

/-- The narrow tube in the coordinates over the line. -/
theorem punctMap_narrowTube (p : Torus × ℝ) :
    punctMap narrowTube 0 p = linePoint (p.1, height p.2) := by
  show tubeMap 0 (_, radialShrink 4 _) = tubeMap 0 _
  rw [radialShrink, Complex.normSq_eq_norm_sq, norm_exp_smul, smul_smul, exp_neg_height]

theorem contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_id.add (((contDiff_const.add (contDiff_const.mul
    ((Real.contDiff_exp.comp contDiff_id.neg).pow 2))).log fun t => by
      simp only [Function.comp_apply]; positivity).div_const 2)

theorem deriv_height_pos (t : ℝ) : 0 < deriv height t := by
  have he := Real.exp_pos (-t)
  have h1 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h : HasDerivAt height (1 + 4 * (2 * Real.exp (-t) * -Real.exp (-t)) /
      (1 + 4 * Real.exp (-t) ^ 2) / 2) t := by
    have h2 : HasDerivAt (fun y => 1 + 4 * Real.exp (-y) ^ 2)
        (4 * (2 * Real.exp (-t) * -Real.exp (-t))) t := by
      simpa using ((h1.fun_pow 2).const_mul (4 : ℝ)).const_add 1
    exact (hasDerivAt_id' t).fun_add ((h2.log (by positivity)).div_const 2)
  rw [h.deriv]
  field_simp
  nlinarith

theorem range_height : range height = Ioi (Real.log 2) := by
  ext s
  have hlog : ∀ u, Real.log 2 < u ↔ 4 * Real.exp (-u) ^ 2 < 1 := fun u => by
    have h : ∀ {c : ℝ}, 0 ≤ c → (4 * c ^ 2 < 1 ↔ c < 1 / 2) := fun {c} hc =>
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [h (Real.exp_pos _).le, ← Real.lt_log_iff_exp_lt (by norm_num), one_div, Real.log_inv,
      neg_lt_neg_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine (hlog _).2 ?_
    rw [exp_neg_height, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  · intro hs
    have h0 : 0 < 1 - 4 * Real.exp (-s) ^ 2 := sub_pos.2 ((hlog s).1 hs)
    refine ⟨s + Real.log (1 - 4 * Real.exp (-s) ^ 2) / 2, ?_⟩
    have he : Real.exp (-(s + Real.log (1 - 4 * Real.exp (-s) ^ 2) / 2)) ^ 2 =
        Real.exp (-s) ^ 2 / (1 - 4 * Real.exp (-s) ^ 2) := by
      rw [neg_add, Real.exp_add, mul_pow, Real.exp_neg (_ / 2), inv_pow, Real.exp_half,
        Real.exp_log h0, Real.sq_sqrt h0.le, div_eq_mul_inv]
    rw [height, he, show 1 + 4 * (Real.exp (-s) ^ 2 / (1 - 4 * Real.exp (-s) ^ 2)) =
      (1 - 4 * Real.exp (-s) ^ 2)⁻¹ by field_simp; ring, Real.log_inv]
    ring

/-- A point of the narrow tube is nearer to the unknot than to the axis. -/
theorem two_mul_norm_wCoord_narrowTube (i : Fin 1) (p : ℝ × ℂ) :
    2 * ‖wCoord (narrowTube i p : EuclideanSpace ℝ (Fin 4))‖ <
      ‖zCoord (narrowTube i p : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [narrowTube_apply, wCoord_tubeMap, zCoord_tubeMap, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h : 2 * ‖radialShrink 4 p.2‖ < 1 := by
    have h4 := mul_normSq_radialShrink_lt (by norm_num : (0 : ℝ) ≤ 4) p.2
    rw [Complex.normSq_eq_norm_sq] at h4
    nlinarith [norm_nonneg (radialShrink 4 p.2)]
  calc 2 * ((√(1 + ‖radialShrink 4 p.2‖ ^ 2))⁻¹ * ‖radialShrink 4 p.2‖)
      = (√(1 + ‖radialShrink 4 p.2‖ ^ 2))⁻¹ * (2 * ‖radialShrink 4 p.2‖) := by ring
    _ < (√(1 + ‖radialShrink 4 p.2‖ ^ 2))⁻¹ * 1 := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := mul_one _

end SeibergWitten.TorsionSide.Unknot

end
