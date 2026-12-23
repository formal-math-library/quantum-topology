/-
The solid torus as the exterior of a great circle of the 3-sphere.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Classify
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumCoord
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Models.FurtherTheory.ChargeChern.SolidTorus

/-!
# The solid torus in the 3-sphere

The product of the circle and the closed disc is the exterior of a great circle of the 3-sphere.
The quaternion frame of the sphere gives its vector fields coordinates in `ℝ × ℂ`, and every
continuous map to `ℝ × ℂ` is that of a field.

## Main definitions

* `FurtherTheory.SolidTorusModel.toSphere`: the embedding.
* `FurtherTheory.SolidTorusModel.ofSphere`: its inverse, extended to the complement of the circle.
* `FurtherTheory.SolidTorusModel.reading`: the coordinates of a field.
* `FurtherTheory.SolidTorusModel.unread`: the vector with given coordinates.

## Main results

* `FurtherTheory.SolidTorusModel.fieldCoord_toSphere`: the coordinates of a vector.
* `FurtherTheory.SolidTorusModel.reading_snd_ne_zero`: a vector directed outwards is not vertical.
* `FurtherTheory.SolidTorusModel.dualCoreTube_eq`: the solid torus in the coordinates of a tube.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold PoleDegree

noncomputable section

namespace FurtherTheory.SolidTorusModel

open Manifold3.ChargeDetermined Manifold3.UnknotSurgery Knot.SphereTube

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A pair of complex numbers as a vector of `ℝ⁴`. -/
def pairVec : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Manifold3.UnknotSurgery.ofCoords p.1 p.2
      map_add' := fun p q => by ext i; fin_cases i <;> simp [Manifold3.UnknotSurgery.ofCoords]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [Manifold3.UnknotSurgery.ofCoords] }

theorem pairVec_apply (p : ℂ × ℂ) : pairVec p = Manifold3.UnknotSurgery.ofCoords p.1 p.2 := rfl

/-- The solid torus as the exterior of a great circle of the 3-sphere. -/
def toSphere (x : Circle × ClosedBall 2) : S3 :=
  Manifold3.TorusKnotSum.ofPair (plane.symm x.2.val) x.1

/-- The coordinates of the solid torus in the plane. -/
def coords (x : Circle × ClosedBall 2) : ℂ × ℂ := (plane.symm x.2.val, (x.1 : ℂ))

theorem contMDiff_coords : ContMDiff ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ × ℂ) ∞ coords :=
  (plane.symm.contDiff.contMDiff.comp (ClosedBall.contMDiff_val.comp contMDiff_snd)).prodMk_space
    (contMDiff_circle_coe.comp contMDiff_fst)

theorem contMDiff_toSphere : ContMDiff ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) ∞ toSphere := fun x =>
  Manifold3.TorusKnotSum.contMDiffAt_ofPair
    (plane.symm.contDiff.contMDiff.comp (ClosedBall.contMDiff_val.comp contMDiff_snd) x)
    (contMDiff_circle_coe.comp contMDiff_fst x) (Or.inr (Circle.coe_ne_zero _))

theorem mfderiv_coords (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (x : Circle × ClosedBall 2) :
    mfderiv ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ × ℂ) coords x (vec a v x) =
      ((plane.symm v, (a : ℂ) * (Complex.I * (x.1 : ℂ))) : ℂ × ℂ) := by
  have hc := (contMDiff_coords.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h1 : HasMFDerivAt ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ) (fun x : Circle × ClosedBall 2 => (x.1 : ℂ)) x
      ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x.1).comp
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) x.1) (TangentSpace (𝓡∂ 2) x.2))) :=
    ((contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x
      (hasMFDerivAt_fst x)
  have h2 : HasMFDerivAt ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ)
      (fun x : Circle × ClosedBall 2 => plane.symm x.2.val) x
      ((plane.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val x.2).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 1) x.1) (TangentSpace (𝓡∂ 2) x.2)))) :=
    plane.symm.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp x
      ((ClosedBall.contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        (hasMFDerivAt_snd x))
  have e1 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.hasMFDerivAt.comp x hc).mfderiv.symm.trans
    h1.mfderiv
  have e2 := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.hasMFDerivAt.comp x hc).mfderiv.symm.trans
    h2.mfderiv
  refine Prod.ext ?_ ?_
  · exact (congrArg (fun T => T (vec a v x)) e2).trans (congrArg plane.symm
      ((ClosedBall.derivEquiv x.2).apply_symm_apply v))
  · refine (congrArg (fun T => T (vec a v x)) e1).trans ?_
    refine ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x.1).map_smul a
      (Surface.circleTangent x.1)).trans ?_
    exact (congrArg (a • ·) (Surface.mfderiv_coe_circleTangent x.1)).trans Complex.real_smul

theorem pairVec_ne_zero (x : Circle × ClosedBall 2) : pairVec (coords x) ≠ 0 :=
  Manifold3.TorusKnotSum.ofCoords_ne_zero (Or.inr (Circle.coe_ne_zero _))

theorem norm_pairVec_sq (x : Circle × ClosedBall 2) :
    ‖pairVec (coords x)‖ ^ 2 = 1 + ‖x.2.val‖ ^ 2 := by
  rw [pairVec_apply, Manifold3.UnknotSurgery.norm_sq_eq, Manifold3.UnknotSurgery.zCoord_ofCoords,
    Manifold3.UnknotSurgery.wCoord_ofCoords, coords, Circle.norm_coe, plane.symm.norm_map]
  ring

theorem coe_toSphere (x : Circle × ClosedBall 2) :
    (toSphere x : EuclideanSpace ℝ (Fin 4)) = ‖pairVec (coords x)‖⁻¹ • pairVec (coords x) :=
  Schoenflies.coe_sphereRetraction (pairVec_ne_zero x)

/-- The derivative of the embedding, up to a multiple of the position. -/
theorem exists_mvfderiv_toSphere (a : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (x : Circle × ClosedBall 2) :
    ∃ r : ℝ, mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (toSphere x)
        (mfderiv ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere x (vec a v x)) =
      ‖pairVec (coords x)‖⁻¹ • pairVec (plane.symm v, (a : ℂ) * (Complex.I * (x.1 : ℂ))) +
        r • pairVec (coords x) := by
  have hN : DifferentiableAt ℝ (fun p => ‖pairVec p‖⁻¹) (coords x) :=
    ((pairVec.differentiableAt).norm ℝ (pairVec_ne_zero x)).inv
      (norm_ne_zero_iff.2 (pairVec_ne_zero x))
  have hG := hN.hasFDerivAt.smul (pairVec.hasFDerivAt (x := coords x))
  have hc := (contMDiff_coords.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h1 := (hG.hasMFDerivAt.comp x hc).mfderiv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h2 := (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (m := 1)
    (toSphere x)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x
      ((contMDiff_toSphere x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have e : (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) ∘ toSphere =
      ((fun p => ‖pairVec p‖⁻¹) • ⇑pairVec) ∘ coords := funext coe_toSphere
  refine ⟨fderiv ℝ (fun p => ‖pairVec p‖⁻¹) (coords x)
    (plane.symm v, (a : ℂ) * (Complex.I * (x.1 : ℂ))), ?_⟩
  rw [← mfderiv_coords]
  exact congrArg (fun T => T (vec a v x)) (h2.symm.trans (e ▸ h1))

/-- Multiplication of quaternions is homogeneous. -/
theorem quatMul_smul_left (r : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (e : EuclideanSpace ℝ (Fin 3)) :
    quatMul (r • y) e = r • quatMul y e := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

/-- **The quaternion coordinates of the image of a tangent vector.** -/
theorem fieldCoord_toSphere (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (x : Circle × ClosedBall 2) :
    fieldCoord (toSphere x) (mfderiv ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere x (vec a v x)) =
      (1 + ‖x.2.val‖ ^ 2)⁻¹ • ((conj (plane.symm x.2.val) * plane.symm v).im - a,
        (x.1 : ℂ) * (a * Complex.I * conj (plane.symm x.2.val) - conj (plane.symm v))) := by
  obtain ⟨r, hr⟩ := exists_mvfderiv_toSphere a v x
  have hc : (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe x.1
    rw [Complex.normSq_apply] at this
    linarith
  have h : ∀ j : Fin 3, (quatFrame (toSphere x)).symm
      (mfderiv ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere x (vec a v x)) j = (1 + ‖x.2.val‖ ^ 2)⁻¹ *
        inner ℝ (pairVec (plane.symm v, (a : ℂ) * (Complex.I * (x.1 : ℂ))))
          (quatMul (pairVec (coords x)) (EuclideanSpace.single j 1)) := fun j => by
    rw [quatFrame_symm_apply, hr, coe_toSphere, quatMul_smul_left, inner_smul_right,
      inner_add_left, inner_smul_left, inner_smul_left, inner_quatMul_self, ← norm_pairVec_sq]
    simp only [map_inv₀, conj_trivial, mul_zero, add_zero]
    rw [← mul_assoc, ← mul_inv, ← sq]
  clear hr
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  generalize plane.symm v = b at *
  generalize (1 + ‖x.2.val‖ ^ 2)⁻¹ = s at *
  simp [pairVec_apply, coords, Manifold3.UnknotSurgery.ofCoords, PiLp.inner_apply,
    Fin.sum_univ_four, quatMul] at h0 h1 h2
  refine Prod.ext (h0.trans ?_)
    (Complex.ext (Eq.trans ?_ (h1.trans ?_)) (Eq.trans ?_ (h2.trans ?_)))
  · simp
    left
    linear_combination -a * hc
  · simp [fieldCoord, pairOf]
  · simp
    left
    ring
  · simp [fieldCoord, pairOf]
  · simp
    left
    ring


/-- Every tangent vector is of this form. -/
theorem exists_eq_vec {x : Circle × ClosedBall 2} (w : TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x) :
    ∃ (a : ℝ) (b : ℂ), w = vec a (plane b) x := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) (V := TangentSpace (𝓡 1) x.1)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (Surface.circleTangent_ne_zero x.1) w.1
  refine ⟨a, plane.symm (ClosedBall.derivEquiv x.2 w.2), Prod.ext ha.symm ?_⟩
  show w.2 = (ClosedBall.derivEquiv x.2).symm _
  rw [plane.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The quaternion coordinates of a field of the solid torus. -/
def reading (u : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x)
    (x : Circle × ClosedBall 2) : ℝ × ℂ :=
  fieldCoord (toSphere x) (mfderiv ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere x (u x))

/-- The part along the circle of the vector with given quaternion coordinates. -/
def along (x : Circle × ClosedBall 2) (h : ℝ × ℂ) : ℝ :=
  -h.1 - (conj (plane.symm x.2.val) * ((x.1 : ℂ) * conj h.2)).im

/-- The tangent vector with given quaternion coordinates. -/
def unread (h : ℝ × ℂ) (x : Circle × ClosedBall 2) : TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x :=
  vec (along x h) (plane (-(along x h * Complex.I * plane.symm x.2.val) -
    (1 + ‖x.2.val‖ ^ 2 : ℝ) * ((x.1 : ℂ) * conj h.2))) x

theorem reading_unread (h : ℝ × ℂ) (x : Circle × ClosedBall 2) : reading (unread h) x = h := by
  rw [reading, unread, fieldCoord_toSphere, plane.symm_apply_apply,
    inv_smul_eq_iff₀ (by positivity : (1 + ‖x.2.val‖ ^ 2 : ℝ) ≠ 0)]
  have hA : along x h = -h.1 - (conj (plane.symm x.2.val) * ((x.1 : ℂ) * conj h.2)).im := rfl
  have hc : (x.1 : ℂ) * conj (x.1 : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hz : conj (plane.symm x.2.val) * plane.symm x.2.val = ((‖x.2.val‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', plane.symm.norm_map]
    push_cast
    rfl
  generalize plane.symm x.2.val = ζ at *
  generalize along x h = A at *
  generalize ‖x.2.val‖ ^ 2 = r at *
  refine Prod.ext ?_ ?_
  · have e : conj ζ * (-(A * Complex.I * ζ) - ((1 + r : ℝ) : ℂ) * ((x.1 : ℂ) * conj h.2)) =
        -((A * r : ℝ) : ℂ) * Complex.I - ((1 + r : ℝ) : ℂ) * (conj ζ * ((x.1 : ℂ) * conj h.2)) := by
      push_cast at hz ⊢
      linear_combination -(A : ℂ) * Complex.I * hz
    simp only [e, Complex.sub_im, Complex.im_ofReal_mul, Prod.smul_fst, smul_eq_mul]
    rw [← Complex.ofReal_neg, Complex.im_ofReal_mul, Complex.I_im, hA]
    ring
  · simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj,
      Prod.smul_snd, Complex.real_smul]
    linear_combination ((1 + r : ℝ) : ℂ) * h.2 * hc

/-- A vector is determined by its coordinates. -/
theorem unread_reading (u : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x)
    (x : Circle × ClosedBall 2) : unread (reading u x) x = u x := by
  obtain ⟨a, b, h⟩ := exists_eq_vec (u x)
  have hN : (1 + ‖x.2.val‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hc : (x.1 : ℂ) * conj (x.1 : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hz : conj (plane.symm x.2.val) * plane.symm x.2.val = ((‖x.2.val‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', plane.symm.norm_map]
    push_cast
    rfl
  have hr : reading u x = (1 + ‖x.2.val‖ ^ 2)⁻¹ • ((conj (plane.symm x.2.val) * b).im - a,
      (x.1 : ℂ) * (a * Complex.I * conj (plane.symm x.2.val) - conj b)) := by
    rw [reading, h, fieldCoord_toSphere, plane.symm_apply_apply]
  have h2 : (x.1 : ℂ) * conj (reading u x).2 = -(((1 + ‖x.2.val‖ ^ 2)⁻¹ : ℝ) : ℂ) *
      (a * Complex.I * plane.symm x.2.val + b) := by
    rw [hr]
    simp only [Prod.smul_snd, Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_conj]
    linear_combination -(((1 + ‖x.2.val‖ ^ 2)⁻¹ : ℝ) : ℂ) *
      (a * Complex.I * plane.symm x.2.val + b) * hc
  have hA : along x (reading u x) = a := by
    have e : conj (plane.symm x.2.val) * ((x.1 : ℂ) * conj (reading u x).2) =
        ((-(1 + ‖x.2.val‖ ^ 2)⁻¹ : ℝ) : ℂ) * (((a * ‖x.2.val‖ ^ 2 : ℝ) : ℂ) * Complex.I +
          conj (plane.symm x.2.val) * b) := by
      rw [h2]
      push_cast at hz ⊢
      linear_combination -(1 + (‖x.2.val‖ : ℂ) ^ 2)⁻¹ * a * Complex.I * hz
    rw [along, e, Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, hr]
    simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  rw [unread, hA, h2, h]
  congr 2
  have : ((1 + ‖x.2.val‖ ^ 2 : ℝ) : ℂ) * (((1 + ‖x.2.val‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hN, Complex.ofReal_one]
  linear_combination (a * Complex.I * plane.symm x.2.val + b) * this

/-- The coordinates vanish with the vector alone. -/
theorem reading_eq_zero_iff {u : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}
    {x : Circle × ClosedBall 2} : reading u x = 0 ↔ u x = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← unread_reading u x, h, unread, vec_eq_zero_iff]
    simp [along]
  · rw [reading, h]
    exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- The coordinates of a continuous field along a map are continuous. -/
theorem continuousOn_reading {X : Type*} [TopologicalSpace X] {K : Set X}
    {γ : X → Circle × ClosedBall 2}
    {F : X → ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}
    (hF : ContinuousOn (fun a => (⟨γ a, F a (γ a)⟩ :
      TangentBundle ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2))) K) :
    ContinuousOn (fun a => reading (F a) (γ a)) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hT : Continuous (tangentMap (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4))) :=
    ContMDiff.continuous_tangentMap (n := ∞) contMDiff_coe_sphere (by simp)
  have hS : Continuous (tangentMap ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere) :=
    contMDiff_toSphere.continuous_tangentMap (by simp)
  have hγ : ContinuousOn γ K := (FiberBundle.continuous_proj
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (TangentSpace ((𝓡 1).prod (𝓡∂ 2)) : Circle × ClosedBall 2 → Type)).comp_continuousOn hF
  have h1 := (((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous).comp hT).comp hS).comp_continuousOn hF
  exact continuousOn_fieldCoord (γ := fun a => toSphere (γ a))
    (v := fun a => mfderiv ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere (γ a) (F a (γ a)))
    (contMDiff_toSphere.continuous.comp_continuousOn hγ) h1

/-- The vector with given coordinates depends on them continuously. -/
theorem continuousOn_unread {X : Type*} [TopologicalSpace X] {K : Set X}
    {γ : X → Circle × ClosedBall 2} {h : X → ℝ × ℂ} (hγ : ContinuousOn γ K)
    (hh : ContinuousOn h K) :
    ContinuousOn (fun a => (⟨γ a, unread (h a) (γ a)⟩ :
      TangentBundle ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2))) K := by
  rw [continuousOn_iff_continuous_domRestrict] at hγ hh ⊢
  have hz : Continuous fun a : K => plane.symm (γ a).2.val :=
    plane.symm.continuous.comp (ClosedBall.continuous_val.comp (continuous_snd.comp hγ))
  have hn : Continuous fun a : K => ‖(γ a).2.val‖ :=
    continuous_norm.comp (ClosedBall.continuous_val.comp (continuous_snd.comp hγ))
  have hc : Continuous fun a : K => ((γ a).1 : ℂ) * conj (h a).2 :=
    (continuous_subtype_val.comp (continuous_fst.comp hγ)).mul
      (Complex.continuous_conj.comp (continuous_snd.comp hh))
  have ha : Continuous fun a : K => along (γ a) (h a) :=
    (continuous_fst.comp hh).neg.sub
      (Complex.continuous_im.comp ((Complex.continuous_conj.comp hz).mul hc))
  exact continuous_vec ha (plane.continuous.comp (((((Complex.continuous_ofReal.comp ha).mul
    continuous_const).mul hz).neg).sub ((Complex.continuous_ofReal.comp
      (continuous_const.add (hn.pow 2))).mul hc))) hγ

/-- A vector is directed outwards when its part along the disc increases the norm. -/
theorem isOutward_iff {x : Circle × ClosedBall 2} (hx : ‖x.2.val‖ = 1)
    (w : TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x) : IsOutward ((𝓡 1).prod (𝓡∂ 2)) x w ↔
      0 < inner ℝ (ClosedBall.derivEquiv x.2 w.2) x.2.val := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold IsOutward at h
    rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq,
      ModelWithCorners.range_eq_univ, interior_univ] at h
    obtain ⟨ε, hε, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    exact (ClosedBall.isOutwardPointing_iff_inner_pos hx w.2).1
      ⟨(ClosedBall.isBoundaryPoint_iff _).2 hx, ε, hε, fun t h0 ht => (h1 ⟨h0, ht⟩).2⟩
  · obtain ⟨a, b, rfl⟩ := exists_eq_vec w
    refine isOutward_vec hx a ?_
    rwa [show ClosedBall.derivEquiv x.2 (vec a (plane b) x).2 = plane b from
      (ClosedBall.derivEquiv x.2).apply_symm_apply _] at h

/-- A vector directed outwards is not vertical in the coordinates. -/
theorem reading_snd_ne_zero
    {u : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}
    {x : Circle × ClosedBall 2} (hx : ‖x.2.val‖ = 1)
    (h : IsOutward ((𝓡 1).prod (𝓡∂ 2)) x (u x)) : (reading u x).2 ≠ 0 := by
  intro h0
  have h2 := (isOutward_iff hx _).1 h
  have e := unread_reading u x
  rw [unread, h0, map_zero, mul_zero, mul_zero, sub_zero] at e
  have h3 : ClosedBall.derivEquiv x.2 (vec (along x (reading u x))
      (plane (-(along x (reading u x) * Complex.I * plane.symm x.2.val))) x).2 =
        plane (-(along x (reading u x) * Complex.I * plane.symm x.2.val)) :=
    (ClosedBall.derivEquiv x.2).apply_symm_apply _
  rw [← e, h3] at h2
  nth_rw 2 [← plane.apply_symm_apply x.2.val] at h2
  rw [plane.inner_map_map, Complex.inner] at h2
  refine h2.ne' ?_
  simp
  ring

/-! ### The inverse of the embedding -/

/-- The point of the closed disc nearest to a complex number. -/
def cap (ζ : ℂ) : ClosedBall 2 :=
  ClosedBall.mk (plane (CircleLog.retract ζ))
    ((plane.norm_map _).trans_le (mem_closedBall_zero_iff.1 (CircleLog.retract_mem ζ)))

theorem continuous_cap : Continuous cap :=
  ClosedBall.isEmbedding_val.continuous_iff.2 (plane.continuous.comp CircleLog.continuous_retract)

theorem cap_plane_symm (y : ClosedBall 2) : cap (plane.symm y.val) = y :=
  ClosedBall.ext ((congrArg plane (CircleLog.retract_of_mem (mem_closedBall_zero_iff.2
    ((plane.symm.norm_map _).trans_le y.norm_val_le)))).trans (plane.apply_symm_apply _))

theorem plane_symm_cap {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : plane.symm (cap ζ).val = ζ :=
  (plane.symm_apply_apply _).trans (CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 hζ))

theorem norm_cap {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ‖(cap ζ).val‖ = ‖ζ‖ := by
  rw [← plane.symm.norm_map, plane_symm_cap hζ]

/-- The point of the solid torus next to a point of the 3-sphere off the great circle. -/
def ofSphere (y : S3) : Circle × ClosedBall 2 :=
  (Circle.exp (Complex.arg (wCoord y)), cap ((‖wCoord y‖⁻¹ : ℝ) * zCoord y))

theorem continuousOn_ofSphere : ContinuousOn ofSphere {y : S3 | wCoord y ≠ 0} := by
  have hw : Continuous fun y : S3 => wCoord y :=
    contDiff_wCoord.continuous.comp continuous_subtype_val
  exact continuousOn_exteriorCoord.fst.prodMk (continuous_cap.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn (hw.norm.continuousOn.inv₀
      fun y hy => norm_ne_zero_iff.2 hy)).mul
        (contDiff_zCoord.continuous.comp continuous_subtype_val).continuousOn))

theorem exists_coord_toSphere (x : Circle × ClosedBall 2) : ∃ c : ℝ, 0 < c ∧
    zCoord (toSphere x : EuclideanSpace ℝ (Fin 4)) = c * plane.symm x.2.val ∧
      wCoord (toSphere x : EuclideanSpace ℝ (Fin 4)) = c * (x.1 : ℂ) :=
  Manifold3.TorusKnotSum.exists_coord_ofPair (Or.inr (Circle.coe_ne_zero _))

theorem wCoord_toSphere_ne_zero (x : Circle × ClosedBall 2) :
    wCoord (toSphere x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  obtain ⟨c, hc, -, h⟩ := exists_coord_toSphere x
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero _)

theorem ofSphere_toSphere (x : Circle × ClosedBall 2) : ofSphere (toSphere x) = x := by
  obtain ⟨c, hc, h1, h2⟩ := exists_coord_toSphere x
  have hn : ‖wCoord (toSphere x : EuclideanSpace ℝ (Fin 4))‖ = c := by
    rw [h2, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine Prod.ext (Circle.ext ?_) ?_
  · refine (circleExp_arg (wCoord_toSphere_ne_zero x)).trans ?_
    rw [phase, hn, h2, mul_div_cancel_left₀ _ hc0]
  · show cap _ = _
    rw [hn, h1, Complex.ofReal_inv, inv_mul_cancel_left₀ hc0, cap_plane_symm]

theorem toSphere_ofSphere {y : S3} (hy : y ∈ (Knot.SphereTube.tube 0).exterior) :
    toSphere (ofSphere y) = y := by
  have hw := wCoord_ne_zero_of_mem hy
  have hw' := norm_pos_iff.2 hw
  have hle : ‖((‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖⁻¹ : ℝ) : ℂ) *
      zCoord (y : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ hw', mul_one]
    have h1 := (mem_exterior_tube_iff 0 y).1 hy
    have h2 := norm_zCoord_sq y
    rw [sndSq_eq_norm_sq] at h1 h2
    exact le_of_sq_le_sq (by linarith) hw'.le
  rw [toSphere, ofSphere]
  dsimp only
  rw [plane_symm_cap hle, circleExp_arg hw, phase, div_eq_inv_mul, ← Complex.ofReal_inv,
    Manifold3.TorusKnotSum.ofPair_smul (inv_pos.2 hw')]
  exact Manifold3.TorusKnotSum.ofPair_coord y

/-- The solid torus is that of the second great circle. -/
theorem dualCoreTube_eq (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Manifold3.ZeroSurgery.dualCoreTube 0 (t, z) = toSphere (Circle.exp t, cap z) := by
  rw [toSphere]
  dsimp only
  rw [plane_symm_cap hz, ← Manifold3.TorusKnotSum.ofPair_coord
    (Manifold3.ZeroSurgery.dualCoreTube 0 (t, z))]
  have h1 : Manifold3.WeightedAction.fstCoord (Manifold3.ZeroSurgery.dualCoreTube 0 (t, z)) =
      ((rho (t, z))⁻¹ : ℝ) * z := (Kirby.zCoord_swapPairs _).trans ((wCoord_tubeFun 0 (t, z)).trans
        (by simp [twist]))
  have h2 : Manifold3.WeightedAction.sndCoord (Manifold3.ZeroSurgery.dualCoreTube 0 (t, z)) =
      ((rho (t, z))⁻¹ : ℝ) * (Circle.exp t : ℂ) := (Kirby.wCoord_swapPairs _).trans
        ((zCoord_tubeFun 0 (t, z)).trans (by rw [Circle.coe_exp]))
  rw [h1, h2, Manifold3.TorusKnotSum.ofPair_smul (inv_pos.2 (rho_pos _))]

end FurtherTheory.SolidTorusModel
