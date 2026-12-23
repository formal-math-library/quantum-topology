import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.TubeCoordinates
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Transfer

/-!
# A tube about the model of `T(2, 2n + 1)`

The tube about the orbit of `(√3 / 2, 1 / 2)` has the orbits of the circle action on its boundary,
each `4n + 2` meridians and one longitude, and its base point lies where the two solid tori of
the complement meet.
-/

noncomputable section

open Set Topology Real
open scoped ComplexConjugate

namespace Canon.TwoStrandTorusKnot

open SphereThree

variable (n : ℕ)

/-- The shear `(u, w) ↦ (u, u ^ -(2n + 1) i w)` of `S¹ × ℂ`. -/
def orbitShear : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (p.1, (((p.1 ^ (2 * n + 1))⁻¹ : Circle) : ℂ) * (Complex.I * p.2))
  invFun p := (p.1, -Complex.I * (((p.1 ^ (2 * n + 1) : Circle) : ℂ) * p.2))
  left_inv p := Prod.ext rfl (by
    show -Complex.I * (((p.1 ^ (2 * n + 1) : Circle) : ℂ) *
      ((((p.1 ^ (2 * n + 1))⁻¹ : Circle) : ℂ) * (Complex.I * p.2))) = p.2
    rw [← mul_assoc ((p.1 ^ (2 * n + 1) : Circle) : ℂ), ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one, one_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul])
  right_inv p := Prod.ext rfl (by
    show (((p.1 ^ (2 * n + 1))⁻¹ : Circle) : ℂ) *
      (Complex.I * (-Complex.I * (((p.1 ^ (2 * n + 1) : Circle) : ℂ) * p.2))) = p.2
    rw [← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul, ← mul_assoc,
      ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul])
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.mul ?_ (continuous_const.mul continuous_snd))
    exact continuous_subtype_val.comp ((continuous_fst (X := Circle) (Y := ℂ)).pow (2 * n + 1)).inv
  continuous_invFun := by
    refine continuous_fst.prodMk (continuous_const.mul (Continuous.mul ?_ continuous_snd))
    exact continuous_subtype_val.comp ((continuous_fst (X := Circle) (Y := ℂ)).pow (2 * n + 1))

/-- The open tube about the model knot. -/
def modelTubeMap : Circle × ℂ → SphereThree :=
  standardTubeMap ∘ twoStrandTubeMap radius (2 * n + 1) ∘ orbitShear n

/-- The closed tube about the model knot. -/
def modelTube (p : SolidTorus) : SphereThree := modelTubeMap n (p.1, p.2)

lemma one_eighth_le_radius : 1 / 8 ≤ radius := by
  rw [radius, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

lemma isOpenEmbedding_modelTubeMap : IsOpenEmbedding (modelTubeMap n) :=
  isOpenEmbedding_standardTubeMap.comp
    ((isOpenEmbedding_twoStrandTubeMap one_eighth_le_radius ⟨n, rfl⟩).comp
      (orbitShear n).isOpenEmbedding)

theorem isTube_modelTube : IsTube (modelTube n) :=
  ⟨modelTubeMap n, isOpenEmbedding_modelTubeMap n, fun _ => rfl⟩

/-- The distance of the boundary torus from the knot. -/
def tubeWidth : ℝ := 1 / 8 * (√2)⁻¹

lemma tubeWidth_pos : 0 < tubeWidth := by unfold tubeWidth; positivity

lemma tubeWidth_lt_radius : tubeWidth < radius := by
  refine lt_of_lt_of_le ?_ one_eighth_le_radius
  exact mul_lt_of_lt_one_right (by norm_num) (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)

/-- A point of the boundary torus. -/
lemma modelTube_boundaryMap (u w : Circle) :
    modelTube n (SolidTorus.boundaryMap (u, w)) = standardTubeMap (u ^ 2,
      (radius : ℂ) * (u : ℂ) ^ (2 * n + 1) + (tubeWidth : ℂ) *
        ((((u ^ (2 * n + 1))⁻¹ : Circle) : ℂ) * (Complex.I * w))) := by
  simp only [modelTube, modelTubeMap, orbitShear, Function.comp_apply,
    Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, SolidTorus.boundaryMap, twoStrandTubeMap,
    KnotExample.univBall_apply, tubeWidth, norm_mul, Circle.norm_coe, Complex.norm_I, one_mul,
    one_pow, one_add_one_eq_two]

/-- The coordinates of a rotated point. -/
lemma coords_weightedRotation (u : Circle) (x : SphereThree) :
    firstCoord (weightedRotation (2 * n + 1 : ℕ) 2 u x) = (u : ℂ) ^ 2 * firstCoord x ∧
      secondCoord (weightedRotation (2 * n + 1 : ℕ) 2 u x) =
        (u : ℂ) ^ (2 * n + 1) * secondCoord x := by
  constructor <;>
    simp only [weightedRotation, firstCoord_ofCoords, secondCoord_ofCoords, zpow_natCast,
      Circle.coe_pow]

theorem tubeCore_modelTube : tubeCore (modelTube n) = knot n := by
  let x₀ : SphereThree := standardTubeMap (1, (radius : ℂ))
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √(1 + Complex.normSq (radius : ℂ)) = 2 / √3 := by
    rw [Complex.normSq_ofReal, radius, div_mul_div_comm, Real.mul_self_sqrt (by norm_num),
      show (1 : ℝ) + 1 * 1 / 3 = (2 / √3) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
  rw [← weightedOrbit_eq_knot n (x₀ := x₀)]
  · refine congrArg range (funext fun u => ?_)
    show standardTubeMap (twoStrandTubeMap radius (2 * n + 1) (orbitShear n (u, 0))) =
      weightedRotation _ _ u x₀
    simp only [orbitShear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mul_zero,
      twoStrandTubeMap, OpenPartialHomeomorph.univBall_apply_zero, add_zero]
    have hn : Complex.normSq ((radius : ℂ) * (u : ℂ) ^ (2 * n + 1)) =
        Complex.normSq (radius : ℂ) := by
      rw [map_mul, map_pow, Circle.normSq_coe, one_pow, mul_one]
    refine ext_coord ?_ ?_
    · rw [(coords_weightedRotation n u x₀).1]
      simp [x₀, firstCoord_standardTubeMap, hn, div_eq_mul_inv]
    · rw [(coords_weightedRotation n u x₀).2]
      simp [x₀, secondCoord_standardTubeMap, hn, div_eq_mul_inv]
      ring
  · rw [firstCoord_standardTubeMap, hs]
    push_cast
    field_simp
  · rw [secondCoord_standardTubeMap, hs, radius]
    push_cast
    field_simp

/-- The orbit of a point of the boundary torus runs `4n + 2` times round and once along it. -/
theorem modelTube_orbit (u : Circle) :
    modelTube n (SolidTorus.boundaryMap (u, u ^ (4 * n + 2))) =
      weightedRotation (2 * n + 1 : ℕ) 2 u (modelTube n (SolidTorus.boundaryMap (1, 1))) := by
  have h : (((u ^ (2 * n + 1))⁻¹ : Circle) : ℂ) *
      (Complex.I * ((u ^ (4 * n + 2) : Circle) : ℂ)) = Complex.I * (u : ℂ) ^ (2 * n + 1) := by
    rw [mul_left_comm, ← Circle.coe_mul, ← Circle.coe_pow]
    exact congrArg (fun v : Circle => Complex.I * (v : ℂ))
      (inv_mul_eq_of_eq_mul (by rw [← pow_add]; congr 1; ring))
  have hn : Complex.normSq ((radius : ℂ) * (u : ℂ) ^ (2 * n + 1) +
      (tubeWidth : ℂ) * (Complex.I * (u : ℂ) ^ (2 * n + 1))) =
        Complex.normSq ((radius : ℂ) + tubeWidth * Complex.I) := by
    rw [← mul_assoc, ← add_mul, map_mul, map_pow, Circle.normSq_coe, one_pow, mul_one]
  rw [modelTube_boundaryMap, modelTube_boundaryMap, h]
  refine ext_coord ?_ ?_
  · rw [(coords_weightedRotation n u _).1]
    simp [firstCoord_standardTubeMap, hn, div_eq_mul_inv]
  · rw [(coords_weightedRotation n u _).2]
    simp [secondCoord_standardTubeMap, hn]
    ring

/-- The tube in the coordinates `(t, x + i y)` before the standard tube. -/
def modelCoordinates (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let k : ℝ := 2 * n + 1
  let e : ℝ := 1 / 8 * (√(1 + v 1 ^ 2 + v 2 ^ 2))⁻¹
  !₂[2 * v 0,
    radius * Real.cos (k * v 0) + e * (Real.sin (k * v 0) * v 1 - Real.cos (k * v 0) * v 2),
    radius * Real.sin (k * v 0) + e * (Real.cos (k * v 0) * v 1 + Real.sin (k * v 0) * v 2)]

lemma modelTubeMap_chart (v : EuclideanSpace ℝ (Fin 3)) :
    ofSphereThree (modelTubeMap n (Circle.exp (v 0), ⟨v 1, v 2⟩)) =
      standardTubeChart (modelCoordinates n v) := by
  have hk : Circle.exp (v 0) ^ (2 * n + 1) = Circle.exp ((2 * n + 1 : ℝ) * v 0) := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul]; push_cast; rfl
  have h2 : Circle.exp (v 0) ^ 2 = Circle.exp (2 * v 0) := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul]; norm_num
  have hn : ‖(((Circle.exp ((2 * n + 1 : ℝ) * v 0))⁻¹ : Circle) : ℂ) *
      (Complex.I * (⟨v 1, v 2⟩ : ℂ))‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by
    rw [norm_mul, Circle.norm_coe, norm_mul, Complex.norm_I, one_mul, one_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  simp only [modelTubeMap, Function.comp_apply, orbitShear, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk, twoStrandTubeMap, KnotExample.univBall_apply, standardTubeChart, hk]
  rw [← Circle.coe_pow, hk, h2, hn, ← add_assoc]
  have hexp : ∀ a, (Circle.exp a : ℂ) = ⟨Real.cos a, Real.sin a⟩ := fun a =>
    Complex.ext (by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
      (by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
  rw [← Circle.exp_neg, hexp, hexp]
  congr 3
  apply Complex.ext <;> simp [modelCoordinates]
  ring_nf
  simp

lemma continuous_modelCoordinates : Continuous (modelCoordinates n) := by
  have he : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      1 / 8 * (√(1 + v 1 ^ 2 + v 2 ^ 2))⁻¹ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun v =>
      Real.sqrt_ne_zero'.2 (by positivity))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp only <;> fun_prop

lemma locally_injective_modelChart (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ r > 0, InjOn (standardTubeChart ∘ modelCoordinates n) (Metric.ball p r) := by
  refine ⟨π, pi_pos, fun u hu v hv h => ?_⟩
  have hne : ∀ w, modelTubeMap n w ≠ northPole := fun w => standardTubeMap_ne_northPole _
  have h' := (isOpenEmbedding_modelTubeMap n).injective
    ((toSphereThree_ofSphereThree (hne (Circle.exp (u 0), ⟨u 1, u 2⟩))).symm.trans
      ((congrArg toSphereThree (((modelTubeMap_chart n u).trans h).trans
        (modelTubeMap_chart n v).symm)).trans
          (toSphereThree_ofSphereThree (hne (Circle.exp (v 0), ⟨v 1, v 2⟩)))))
  simp only [Prod.mk.injEq, Complex.ext_iff] at h'
  obtain ⟨he, h1, h2⟩ := h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hb : ∀ x ∈ Metric.ball p π, |x 0 - p 0| < π := fun x hx => by
    refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hx)
    simpa using PiLp.norm_apply_le (x - p) 0
  have hu' := abs_lt.1 (hb u hu)
  have hv' := abs_lt.1 (hb v hv)
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by
    have : |(m : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    exact_mod_cast this)
  ext i
  fin_cases i
  · simpa using hm
  · exact h1
  · exact h2

/-- The derivative of `modelCoordinates` at the origin, as a matrix. -/
def modelDerivative : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0; 0, 0, -(1 / 8); radius * (2 * n + 1), 1 / 8, 0]

lemma hasFDerivAt_modelCoordinates :
    HasFDerivAt (modelCoordinates n)
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (modelDerivative n))) 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i) (p i) 0 :=
    fun i => (p i).hasFDerivAt
  have hR : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => 1 + v 1 ^ 2 + v 2 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    refine ((((hp 1).pow 2).const_add 1).add ((hp 2).pow 2)).congr_fderiv ?_
    ext v
    simp
  have he := ((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3))
    (hR.sqrt (by simp))).const_mul (1 / 8 : ℝ)
  have hk := (hp 0).const_mul (2 * n + 1 : ℝ)
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i <;> simp only [modelCoordinates]
  · refine ((hp 0).const_mul (2 : ℝ)).congr_fderiv ?_
    ext v
    simp [p, modelDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ((hk.cos.const_mul radius).add
      (he.mul ((hk.sin.mul (hp 1)).sub (hk.cos.mul (hp 2))))).congr_fderiv ?_
    ext v
    simp [p, modelDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ((hk.sin.const_mul radius).add
      (he.mul ((hk.cos.mul (hp 1)).add (hk.sin.mul (hp 2))))).congr_fderiv ?_
    ext v
    simp [p, modelDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

lemma det_modelDerivative_pos :
    0 < LinearMap.det (Matrix.toEuclideanLin (modelDerivative n)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, modelDerivative, Matrix.toLpLin_apply]

/-- The tube about the model knot preserves orientation. -/
theorem isOrientationPreservingTube_modelTube : IsOrientationPreservingTube (modelTube n) := by
  refine ⟨modelTubeMap n, isOpenEmbedding_modelTubeMap n, fun _ => rfl, fun v _ => ?_⟩
  rw [funext (modelTubeMap_chart n)]
  let L := LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin (modelDerivative n))
    (det_modelDerivative_pos n).ne'
  have hc := continuous_standardTubeChart.comp (continuous_modelCoordinates n)
  refine isOrientationPreservingAt_iff.2 ((hasLocalClass_iff_of_locally_injective
    hc (locally_injective_modelChart n) v 0).2 ?_)
  refine isOrientationPreservingAt_iff.1 (IsOrientationPreservingAt.comp
    (isOrientationPreservingAt_standardTubeChart _) ?_
    (continuous_modelCoordinates n).continuousAt
    (Filter.Eventually.of_forall fun _ => continuous_standardTubeChart.continuousAt) ?_)
  · rw [isOrientationPreservingAt_iff_det_pos (L := L.toContinuousLinearEquiv)
      (hasFDerivAt_modelCoordinates n)
      (Filter.Eventually.of_forall fun _ => (continuous_modelCoordinates n).continuousAt)]
    exact det_modelDerivative_pos n
  · obtain ⟨r, hr, hi⟩ := locally_injective_standardTubeChart (modelCoordinates n 0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
      self_mem_nhdsWithin] with y hy hne h
    exact hne (hi hy (Metric.mem_ball_self hr) h)

end Canon.TwoStrandTorusKnot

end
