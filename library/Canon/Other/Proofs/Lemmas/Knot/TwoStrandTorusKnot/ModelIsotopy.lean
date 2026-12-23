import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Dilation
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Tube

/-!
# The torus knot of type `(2, 2n + 1)` is isotopic to its model

Both curves wind twice round the vertical axis and `2n + 1` times round the same meridian circle
of the standard torus, at different speeds. Interpolating linearly gives a family of knots, so
orientation-preserving maps of the sphere carry the one onto the other.

## Main results

* `Canon.TwoStrandTorusKnot.exists_preserving_image_torusLink`
-/

noncomputable section

open scoped ContDiff Real
open Real Set

namespace Canon.TwoStrandTorusKnot

variable (n : ℕ)

/-- The angle about the axis of the `s`th curve between the torus knot and its model. -/
def betweenAngle (s u : ℝ) : ℝ := 2 * π * (2 * u - (1 - s) / (2 * (2 * n + 1)))

/-- The angle in the meridian section. -/
def sectionPhase (u : ℝ) : ℝ := 2 * π * ((2 * n + 1) * u)

/-- The distance from the axis of the `s`th curve. -/
def betweenRadius (s u : ℝ) : ℝ :=
  (1 - s) * (2 + sin (sectionPhase n u)) + s * (3 / (2 - sin (sectionPhase n u)))

/-- The height of the `s`th curve. -/
def betweenHeight (s u : ℝ) : ℝ :=
  cos (sectionPhase n u) * ((1 - s) + s * (√3 / (2 - sin (sectionPhase n u))))

/-- The `s`th curve between the torus knot and its model scaled by `√3`. -/
def betweenKnots (s u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[betweenRadius n s u * cos (betweenAngle n s u), betweenRadius n s u * sin (betweenAngle n s u),
    betweenHeight n s u]

lemma two_sub_sin_pos (u : ℝ) : 0 < 2 - sin (sectionPhase n u) := by
  linarith [sin_le_one (sectionPhase n u)]

lemma mix_pos {s c d : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : 0 < c) (hd : 0 < d) :
    0 < (1 - s) * c + s * d := by
  rcases hs.2.eq_or_lt with h | h
  · simp [h, hd]
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hc) (mul_nonneg hs.1 hd.le)

lemma betweenRadius_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) : 0 < betweenRadius n s u :=
  mix_pos hs (by linarith [neg_one_le_sin (sectionPhase n u)])
    (div_pos three_pos (two_sub_sin_pos n u))

lemma contDiff_betweenKnots : ContDiff ℝ ∞ fun x : ℝ × ℝ => betweenKnots n x.1 x.2 := by
  have hD : ∀ x : ℝ × ℝ, 2 - sin (2 * π * ((2 * n + 1) * x.2)) ≠ 0 := fun x =>
    (two_sub_sin_pos n x.2).ne'
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;>
    simp [betweenKnots, betweenRadius, betweenHeight, betweenAngle, sectionPhase] <;>
    fun_prop (disch := assumption)

lemma betweenKnots_periodic (s : ℝ) : Function.Periodic (betweenKnots n s) 1 := by
  intro u
  have h3 : 2 * π * ((2 * n + 1) * (u + 1)) =
      2 * π * ((2 * n + 1) * u) + ((2 * n + 1 : ℕ) : ℤ) * (2 * π) := by push_cast; ring
  have h2 : 2 * π * (2 * (u + 1) - (1 - s) / (2 * (2 * n + 1))) =
      2 * π * (2 * u - (1 - s) / (2 * (2 * n + 1))) + (2 : ℤ) * (2 * π) := by push_cast; ring
  simp only [betweenKnots, betweenRadius, betweenHeight, betweenAngle, sectionPhase, h2, h3,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma deriv_betweenKnots_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    deriv (betweenKnots n s) u ≠ 0 := by
  intro h0
  have hD : ∀ u : ℝ, 2 - sin (2 * π * ((2 * n + 1) * u)) ≠ 0 := fun u =>
    (two_sub_sin_pos n u).ne'
  have hr : Differentiable ℝ (betweenRadius n s) := by
    unfold betweenRadius sectionPhase; fun_prop (disch := assumption)
  have hθ : HasDerivAt (betweenAngle n s) (4 * π) u :=
    ((((hasDerivAt_id u).const_mul 2).sub_const _).const_mul (2 * π)).congr_deriv (by ring)
  have hc : ContDiff ℝ ∞ (betweenKnots n s) :=
    (contDiff_betweenKnots n).comp (contDiff_const.prodMk contDiff_id)
  have hx : deriv (fun v => betweenRadius n s v * cos (betweenAngle n s v)) u = 0 :=
    (KnotExample.deriv_coord hc 0 u).trans (by simp [h0])
  have hy : deriv (fun v => betweenRadius n s v * sin (betweenAngle n s v)) u = 0 :=
    (KnotExample.deriv_coord hc 1 u).trans (by simp [h0])
  rw [((hr u).hasDerivAt.fun_mul hθ.cos).deriv] at hx
  rw [((hr u).hasDerivAt.fun_mul hθ.sin).deriv] at hy
  have hne : betweenRadius n s u * (4 * π) ≠ 0 :=
    mul_ne_zero (betweenRadius_pos n hs u).ne' (by positivity)
  exact hne (by linear_combination cos (betweenAngle n s u) * hy - sin (betweenAngle n s u) * hx -
    betweenRadius n s u * (4 * π) * sin_sq_add_cos_sq (betweenAngle n s u))

lemma betweenKnots_injective_mod {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u v : ℝ}
    (h : betweenKnots n s u = betweenKnots n s v) : ∃ k : ℤ, v = u + k := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [betweenKnots] at h0 h1 h2
  have hru := betweenRadius_pos n hs u
  have hrv := betweenRadius_pos n hs v
  have hr : betweenRadius n s u = betweenRadius n s v := by
    refine (sq_eq_sq₀ hru.le hrv.le).1 ?_
    linear_combination (betweenRadius n s u * cos (betweenAngle n s u) +
      betweenRadius n s v * cos (betweenAngle n s v)) * h0 + (betweenRadius n s u *
      sin (betweenAngle n s u) + betweenRadius n s v * sin (betweenAngle n s v)) * h1 -
      betweenRadius n s u ^ 2 * sin_sq_add_cos_sq (betweenAngle n s u) +
      betweenRadius n s v ^ 2 * sin_sq_add_cos_sq (betweenAngle n s v)
  have hDu := two_sub_sin_pos n u
  have hDv := two_sub_sin_pos n v
  have hsin : sin (sectionPhase n u) = sin (sectionPhase n v) := by
    have e : (sin (sectionPhase n u) - sin (sectionPhase n v)) * ((1 - s) * 1 + s * (3 /
        ((2 - sin (sectionPhase n u)) * (2 - sin (sectionPhase n v))))) =
        betweenRadius n s u - betweenRadius n s v := by
      simp only [betweenRadius]
      generalize sin (sectionPhase n u) = a at hDu
      generalize sin (sectionPhase n v) = b at hDv
      have e1 : 3 / (2 - a) - 3 / (2 - b) = (a - b) * (3 / ((2 - a) * (2 - b))) := by
        rw [div_sub_div _ _ hDu.ne' hDv.ne', ← mul_div_assoc]
        ring
      linear_combination -s * e1
    rw [sub_eq_zero.2 hr] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right
      (mix_pos hs one_pos (div_pos three_pos (mul_pos hDu hDv))).ne')
  have hk : (1 - s) + s * (√3 / (2 - sin (sectionPhase n v))) ≠ 0 := by
    simpa using (mix_pos hs one_pos (div_pos (Real.sqrt_pos.2 three_pos) hDv)).ne'
  simp only [betweenHeight, hsin] at h2
  have hcos := mul_right_cancel₀ hk h2
  rw [hr] at h0 h1
  obtain ⟨a, ha⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hrv.ne' h0) (mul_left_cancel₀ hrv.ne' h1))
  obtain ⟨b, hb⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  simp only [betweenAngle, sectionPhase] at ha hb
  refine ⟨n * a - b, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  push_cast
  linear_combination (n : ℝ) * ha - hb

/-- The knots between the torus knot and its model. -/
def betweenLink (s : Icc (0 : ℝ) 1) : Link where
  numComponents := 1
  curve _ := betweenKnots n s
  smooth _ := (contDiff_betweenKnots n).comp (contDiff_const.prodMk contDiff_id)
  periodic _ := betweenKnots_periodic n s
  deriv_ne_zero _ := deriv_betweenKnots_ne_zero n s.2
  eq_imp i j _ _ h := ⟨Subsingleton.elim i j, betweenKnots_injective_mod n s.2 h⟩

/-- The torus knot is isotopic to the last of them. -/
theorem isIsotopic_torusLink_betweenLink :
    (Link.torusLink 2 (2 * n + 1)).IsIsotopic (betweenLink n ⟨1, by simp⟩) := by
  have hd : Int.gcd 2 (2 * n + 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 ⟨-(n : ℤ), 1, by ring⟩
  have h1 : (Link.torusLink 2 (2 * n + 1)).IsIsotopic (betweenLink n ⟨0, by simp⟩) := by
    refine ⟨finCongr hd, .refl, fun _ => CircleReparam.shift (1 / (4 * (2 * n + 1))),
      fun i t => ?_⟩
    have hi : (i : ℕ) = 0 := by have := i.isLt; simp only [Link.torusLink, hd] at this; omega
    change Link.torusCurve 2 (2 * n + 1) i t =
      betweenKnots n 0 ((CircleReparam.shift (1 / (4 * (2 * n + 1)))).toFun t)
    have hk : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have e3 : sectionPhase n ((CircleReparam.shift (1 / (4 * (2 * n + 1)))).toFun t) =
        2 * π * (2 * n + 1) * t + π / 2 := by
      simp [sectionPhase, CircleReparam.shift]; field_simp; ring
    have e2 : betweenAngle n 0 ((CircleReparam.shift (1 / (4 * (2 * n + 1)))).toFun t) =
        2 * π * 2 * t := by
      simp [betweenAngle, CircleReparam.shift]; field_simp; ring
    generalize (CircleReparam.shift (1 / (4 * (2 * (n : ℝ) + 1)))).toFun t = w at e3 e2 ⊢
    ext j
    fin_cases j <;>
      simp [Link.torusCurve, torusPoint, hd, hi, betweenKnots, betweenRadius, betweenHeight,
        e2, e3, sin_add_pi_div_two, cos_add_pi_div_two]
  exact h1.trans (Link.isIsotopic_of_family (n := 1) (H := fun _ => betweenKnots n)
    (fun _ => contDiff_betweenKnots n) (a := 0) (b := 1)
    (fun s hs => ⟨betweenLink n ⟨s, by rwa [Set.uIcc_of_le zero_le_one] at hs⟩,
      Equiv.refl _, fun _ => rfl⟩)
    (Equiv.refl _) (fun _ => rfl) (Equiv.refl _) fun _ => rfl)

/-- Scaled by `1 / √3`, the last curve runs along the model knot. -/
lemma toSphereThree_betweenKnots (u : ℝ) :
    toSphereThree ((1 / √3) • betweenKnots n 1 u) =
      modelTubeMap n (Circle.exp (2 * π * u), 0) := by
  have hs : √(1 + radius ^ 2) = 2 / √3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), radius, div_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← toSphereThree_ofSphereThree
    (show modelTubeMap n (Circle.exp (2 * π * u), 0) ≠ SphereThree.northPole from
      standardTubeMap_ne_northPole _)]
  refine congrArg toSphereThree ?_
  have h := modelTubeMap_chart n !₂[2 * π * u, 0, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · have hD := (two_sub_sin_pos n u).ne'
    have hS : sin ((2 * n + 1) * (2 * π * u)) = sin (sectionPhase n u) ∧
        cos ((2 * n + 1) * (2 * π * u)) = cos (sectionPhase n u) := by
      rw [sectionPhase, show 2 * π * ((2 * n + 1) * u) = (2 * n + 1) * (2 * π * u) by ring]
      exact ⟨rfl, rfl⟩
    have hq : 1 + (radius * cos (sectionPhase n u)) ^ 2 + (radius * sin (sectionPhase n u)) ^ 2 =
        1 + radius ^ 2 := by
      linear_combination radius ^ 2 * sin_sq_add_cos_sq (sectionPhase n u)
    have hv : modelCoordinates n !₂[2 * π * u, 0, 0] = !₂[2 * (2 * π * u),
        radius * cos (sectionPhase n u), radius * sin (sectionPhase n u)] := by
      simp [modelCoordinates, hS.1, hS.2]
    rw [standardTubeChart_eq, hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hq, hs]
    ext j
    fin_cases j <;>
      simp [betweenKnots, betweenRadius, betweenHeight, betweenAngle, radius,
        show 2 * π * (2 * u) = 2 * (2 * π * u) by ring] <;>
      field_simp <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · exact congrArg (fun w => ofSphereThree (modelTubeMap n (Circle.exp (2 * π * u), w)))
      (Complex.ext (by simp) (by simp))

/-- An ambient isotopy followed by the dilation of factor `1 / √3` carries the torus knot onto
the model. -/
theorem exists_isotopy_image_torusLink : ∃ ψ : AmbientIsotopy,
    (fun x => toSphereThree ((dilationIsotopy (Real.log (1 / √3))).toFun 1 (ψ.toFun 1 x))) ''
      (Link.torusLink 2 (2 * n + 1)).image = knot n := by
  obtain ⟨e, ψ, r, H⟩ := isIsotopic_torusLink_betweenLink n
  refine ⟨ψ, ?_⟩
  rw [← image_image (fun y => toSphereThree ((dilationIsotopy _).toFun 1 y)) (ψ.toFun 1),
    Link.image_eq_of_isotopy e ψ r H, Link.image, ← tubeCore_modelTube n]
  ext x
  simp only [mem_image, mem_iUnion, mem_range]
  have hc : ∀ u, toSphereThree ((dilationIsotopy (Real.log (1 / √3))).toFun 1
      (betweenKnots n 1 u)) = modelTubeMap n (Circle.exp (2 * π * u), 0) := fun u => by
    rw [← toSphereThree_betweenKnots]
    show toSphereThree (Real.exp (1 * Real.log (1 / √3)) • _) = _
    rw [one_mul, Real.exp_log (by positivity)]
  constructor
  · rintro ⟨_, ⟨i, u, rfl⟩, rfl⟩
    exact ⟨Circle.exp (2 * π * u), (hc u).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine ⟨_, ⟨⟨0, one_pos⟩, a / (2 * π), rfl⟩, (hc _).trans ?_⟩
    rw [mul_div_cancel₀ a Real.two_pi_pos.ne']
    rfl

/-- Two orientation-preserving homeomorphisms of the sphere carry the torus knot onto the
model. -/
theorem exists_preserving_image_torusLink :
    ∃ g h : SphereThree ≃ₜ SphereThree,
      IsOrientationPreservingEmbedding (fun x : (univ : Set SphereThree) => g x) ∧
        IsOrientationPreservingEmbedding (fun x : (univ : Set SphereThree) => h x) ∧
          g '' (h '' (Link.torusLink 2 (2 * n + 1)).sphereImage) = knot n := by
  obtain ⟨ψ, hψ⟩ := exists_isotopy_image_torusLink n
  refine ⟨(dilationIsotopy (Real.log (1 / √3))).sphereHomeomorph, ψ.sphereHomeomorph,
    AmbientIsotopy.isOrientationPreservingEmbedding_sphereHomeomorph _,
    AmbientIsotopy.isOrientationPreservingEmbedding_sphereHomeomorph _, ?_⟩
  rw [← hψ, Link.sphereImage, image_image, image_image]
  simp only [AmbientIsotopy.sphereHomeomorph_toSphereThree]

end Canon.TwoStrandTorusKnot

end
