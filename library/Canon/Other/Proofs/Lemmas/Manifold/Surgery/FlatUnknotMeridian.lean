import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Loop.WindingClass

/-!
# Meridians of the unknot and the circle factor of zero surgery

Every positive meridian of the horizontal unit circle winds once round it. After zero surgery the
projection of the product of circle and sphere to the circle takes its class to one turn.

## Main results

* `Canon.CircleSurgery.class_meridian_flat`: the image of a meridian in zero surgery is one turn.
* `Canon.CircleSurgery.exists_isMeridianLoop_flat`: the circle has a meridian.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real Manifold ContDiff

namespace Canon.CircleSurgery

/-- The equations of the unit circle, as one function with values in the plane. -/
def circleNumerator (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨2 * x 2, sqLength x - 1⟩

lemma wCoord_toSphereThree_eq (x : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree x).wCoord = (sqLength x + 1)⁻¹ • circleNumerator x := by
  rw [Complex.real_smul]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp [SphereThree.wCoord, toSphereThree, SphereThree.mk', circleNumerator, div_eq_inv_mul]
  · rw [Complex.im_ofReal_mul]
    simp [SphereThree.wCoord, toSphereThree, SphereThree.mk', circleNumerator, div_eq_inv_mul]

lemma continuous_circleNumerator : Continuous circleNumerator := by
  show Continuous fun x : EuclideanSpace ℝ (Fin 3) => (⟨2 * x 2, sqLength x - 1⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I, sqLength]
  fun_prop

lemma circleNumerator_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    circleNumerator x = 0 ↔ x ∈ (Link.unlink 1).image := by
  have hp : (sqLength x + 1)⁻¹ ≠ 0 := inv_ne_zero (sqLength_add_one_pos x).ne'
  rw [← smul_eq_zero_iff_right hp, ← wCoord_toSphereThree_eq]
  change toSphereThree x ∈ {q : SphereThree | q.wCoord = 0} ↔ _
  rw [← sphereImage_unlink_one]
  exact toSphereThree_injective.mem_set_image

/-- The differential of the equations at the point `p`. -/
def circleNumeratorDeriv (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  ((2 : ℝ) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight (1 : ℂ) +
    ((2 : ℝ) • innerSL ℝ p).smulRight Complex.I

lemma hasFDerivAt_circleNumerator (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt circleNumerator (circleNumeratorDeriv p) p := by
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 2 * x 2)
      ((2 : ℝ) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt).const_mul 2
  have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1)
      ((2 : ℝ) • innerSL ℝ p) p := by
    simpa [two_smul] using ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).sub_const 1
  refine ((h2.smul_const (1 : ℂ)).fun_add (hn.smul_const Complex.I)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  have hx : sqLength x = ‖x‖ ^ 2 := by
    simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  apply Complex.ext <;> simp [circleNumerator, hx, -Complex.ofReal_pow]

/-- A positive meridian of the unit circle winds once round the origin under the equations. -/
theorem hasLogShift_circleNumerator
    {γ : C(Circle, ↥(Link.unlink 1).imageᶜ)} {i : Fin (Link.unlink 1).numComponents}
    (h : IsMeridianLoop (standardOrientation 3) (Link.unlink 1).image ((Link.unlink 1).curve i)
      univ γ) :
    HasLogShift (fun t => circleNumerator (γ (Circle.exp (2 * π * t)))) 1 := by
  obtain ⟨φ, hloc, -, hor, hmem, ⟨s, hs, hsc, hsa⟩, hγ⟩ := h
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  simp only [curve_unlink_one] at hsa
  have hφ : ∀ x, DifferentiableAt ℝ φ x := fun x =>
    ((hloc x).contMDiffAt.mdifferentiableAt (by simp)).differentiableAt
  set A := fderiv ℝ φ 0 with hA
  have hdet : 0 < LinearMap.det A.toLinearMap := by
    have := hor 0
    rw [show differential (𝓡 3) (𝓡 3) φ 0 = A by rw [differential, mfderiv_eq_fderiv]] at this
    exact (preservesOrientation_self_iff_det_pos _ _).1 this
  set τ := s 0
  have e0 : (!₂[0, 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; fin_cases i <;> simp
  have hp : φ 0 = HopfPair.horizontalCircle τ := by rw [← e0]; exact (hsa 0).2
  set c := Real.cos (2 * π * τ) with hc
  set d := Real.sin (2 * π * τ) with hd
  have hcd : c ^ 2 + d ^ 2 = 1 := by rw [hc, hd]; exact Real.cos_sq_add_sin_sq _
  set w := A !₂[0, 0, 1] with hw
  have hline : HasDerivAt (fun z => HopfPair.horizontalCircle (s z)) w 0 := by
    have h1 : HasDerivAt (fun z : ℝ => z • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := φ)
      (by simpa using (hφ 0).hasFDerivAt) h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply]
    rw [show (z • !₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, z] by
      ext i; fin_cases i <;> simp, (hsa z).2]
  have hco : ∀ k : Fin 3, HasDerivAt (fun z => HopfPair.horizontalCircle (s z) k) (w k) 0 :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hline
  have hw2 : w 2 = 0 :=
    (hco 2).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [HopfPair.horizontalCircle]))
  have hrad : c * w 0 + d * w 1 = 0 := by
    have h1 := ((hco 0).pow 2).fun_add ((hco 1).pow 2)
    have h2 := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [HopfPair.horizontalCircle, Real.cos_sq_add_sin_sq]))
    simp [HopfPair.horizontalCircle] at h2
    linarith
  set l := c * w 1 - d * w 0 with hl
  have hl0 : 0 ≤ l := by
    refine GreatCircle.nonneg_of_hasDerivAt
      (h := fun z => Real.sin (2 * π * (s z - τ))) ?_ (by simp [τ]) ?_
    · refine (((hco 1).const_mul c).fun_sub ((hco 0).const_mul d)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      simp [HopfPair.horizontalCircle, mul_sub, Real.sin_sub, hc, hd]
      ring
    · have hlim : Tendsto (fun z => s z - τ) (𝓝 0) (𝓝 0) := by
        simpa [τ] using (hsc.tendsto 0).sub_const τ
      filter_upwards [hlim (Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num))] with z hz
      rcases le_total 0 z with h0 | h0
      · refine mul_nonneg h0 (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
        · have : τ ≤ s z := hs.monotone h0
          nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos, hz.2]
      · refine mul_nonneg_of_nonpos_of_nonpos h0
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
        · have : s z ≤ τ := hs.monotone h0
          nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos, hz.1]
  set u := A !₂[1, 0, 0] with hu
  set v := A !₂[0, 1, 0] with hv
  have hdet3 : 0 < l * (u 2 * (c * v 0 + d * v 1) - (c * u 0 + d * u 1) * v 2) := by
    have e1 : w 0 = -(l * d) := by rw [hl]; linear_combination c * hrad - w 0 * hcd
    have e2 : w 1 = l * c := by rw [hl]; linear_combination d * hrad - w 1 * hcd
    have hmat : LinearMap.det A.toLinearMap =
        (!![u 0, v 0, w 0; u 1, v 1, w 1; u 2, v 2, w 2] : Matrix (Fin 3) (Fin 3) ℝ).det := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      congr 1
      ext a b
      have hb : ∀ b : Fin 3, EuclideanSpace.single b (1 : ℝ) =
          ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] b := fun b => by
        ext k; fin_cases b <;> fin_cases k <;> simp
      fin_cases a <;> fin_cases b <;> simp [LinearMap.toMatrix_apply, hb, u, v, w]
    rw [hmat, Matrix.det_fin_three] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one, hw2, e1, e2] at hdet
    linarith
  have hpos : 0 < u 2 * (c * v 0 + d * v 1) - (c * u 0 + d * u 1) * v 2 :=
    pos_of_mul_pos_right hdet3 hl0
  have hf : HasFDerivAt (circleNumerator ∘ φ)
      ((circleNumeratorDeriv (φ 0)).comp A) 0 :=
    (hasFDerivAt_circleNumerator (φ 0)).comp 0 (hφ 0).hasFDerivAt
  have key := hasLogShift_horizontalCircle
    (continuous_circleNumerator.comp
      (continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt)) hf
    ((circleNumerator_eq_zero_iff _).2 ((hmem 0).2 ⟨by simp, by simp⟩))
    (fun x hx => (hmem x).1 ((circleNumerator_eq_zero_iff _).1 hx))
    (by
      simp only [ContinuousLinearMap.comp_apply, ← hu, ← hv, hp]
      simp [circleNumeratorDeriv, HopfPair.horizontalCircle,
        EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, ← hc, ← hd]
      linarith)
  refine (funext fun t => ?_ : (fun t => circleNumerator (γ (Circle.exp (2 * π * t)))) =
    fun t => (circleNumerator ∘ φ) (Canon.horizontalCircle t)) ▸ key
  rw [Function.comp_apply, hγ, Circle.coe_exp]
  congr 2
  ext i
  fin_cases i <;> simp [Canon.horizontalCircle, Complex.exp_re, Complex.exp_im]

/-- The projection of the product of circle and sphere to the circle. -/
def circleFactor : C(CircleTimesSphere, Circle) := ⟨Prod.fst, continuous_fst⟩

/-- The class on the product of circle and sphere with value `g` on one turn of the circle. -/
def circleFactorClass (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    singularHomology 1 CircleTimesSphere →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (GreatCircle.circleClass g).comp (singularHomologyMap 1 circleFactor)

/-- Zero surgery carries every meridian of the unit circle to one turn of the circle factor. -/
theorem class_meridian_flat (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {γ : C(Circle, ↥(Link.unlink 1).imageᶜ)} {i : Fin (Link.unlink 1).numComponents}
    (h : IsMeridianLoop (standardOrientation 3) (Link.unlink 1).image ((Link.unlink 1).curve i)
      univ γ) {γ' : C(Circle, CircleTimesSphere)}
    (h' : ∀ z, γ' z = flatExterior (toSphereThree (γ z))) :
    circleFactorClass g (loopHomologyClass γ') = g := by
  show GreatCircle.circleClass g (singularHomologyMap 1 circleFactor (loopHomologyClass γ')) = g
  rw [class_of_hasLogShift circleFactor (hasLogShift_circleNumerator h)
    fun t => ?_, GreatCircle.circleClass_turn]
  set z := Circle.exp (2 * π * t)
  have hN : circleNumerator (γ z) ≠ 0 := fun h0 =>
    (γ z).2 ((circleNumerator_eq_zero_iff _).1 h0)
  show ((γ' z).1 : ℂ) = _
  rw [h', flatExterior, stereoProd_eq]
  show ((Circle.exp (2 * π * ((toSphereThree (γ z : EuclideanSpace ℝ (Fin 3))).wCoord.arg /
    (2 * π))) : Circle) : ℂ) = _
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', wCoord_toSphereThree_eq,
    Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 (sqLength_add_one_pos _)),
    Circle.coe_exp, eq_div_iff (by simpa using hN), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

/-- The unit circle has a positive meridian. -/
theorem exists_isMeridianLoop_flat (i : Fin (Link.unlink 1).numComponents) :
    ∃ γ : C(Circle, ↥(Link.unlink 1).imageᶜ),
      IsMeridianLoop (standardOrientation 3) (Link.unlink 1).image ((Link.unlink 1).curve i)
        univ γ :=
  (isOpenTubeFamily_circleTube 0).exists_isMeridianLoop i

end Canon.CircleSurgery

end
