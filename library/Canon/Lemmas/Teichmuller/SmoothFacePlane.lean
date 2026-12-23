/-
The smooth parametrisation of the standard ideal triangle in the coordinates of the plane.
-/
import Canon.Lemmas.Links2.Hyperbolic.PuncturedDisc
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.PositiveFaceMap
import Canon.Lemmas.Teichmuller.PlaneOrientation
import Canon.Lemmas.Teichmuller.SmoothFace
import Canon.Manifold.Orientation.Euclidean

/-!
# The smooth parametrisation in the plane

The parametrisation `Teichmuller.smoothFace` of the standard ideal triangle, read in the plane
through `Surface.planeToTriangle`, is near every point of the triangle, sides included, the
restriction of a smooth map to the upper half-plane whose differential preserves the orientation.

## Main definitions and statements

* `Teichmuller.planeOrientation`: the standard orientation of the upper half-plane.
* `Teichmuller.exists_preservesAt_smoothFace`: the parametrisation is smooth, immersed and
  positively oriented up to the sides.
-/

open UpperHalfPlane Topology Surface Set Filter Module
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace Teichmuller

open Skein.HalfPlaneMoebius (hasFDerivAt_div)

variable (w K μ : ℝ)

/-- The real part of the smooth parametrisation. -/
def faceRe (p : EuclideanSpace ℝ (Fin 2)) : ℝ := -(w * p 0) / (p 1 + w * p 0)

/-- The square of the absolute value of the smooth parametrisation. -/
def faceSq (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (K * (Real.exp (μ * (p 0 / (p 0 + p 1))) * (1 - p 0 - p 1)) + w * p 0) / (p 1 + w * p 0)

/-- The derivative of the real part. -/
theorem hasFDerivAt_faceRe {p : EuclideanSpace ℝ (Fin 2)} (hD : p 1 + w * p 0 ≠ 0) :
    HasFDerivAt (faceRe w) ((-(w * p 1) / (p 1 + w * p 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      (w * p 0 / (p 1 + w * p 0) ^ 2) •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
  have h0 := DiscTriangle.hasFDerivAt_coord p 0
  have h1 := DiscTriangle.hasFDerivAt_coord p 1
  refine (hasFDerivAt_div (h0.const_mul w).fun_neg (h1.add (h0.const_mul w)) hD).congr_fderiv ?_
  ext v
  simp
  field_simp
  ring

/-- The square of the absolute value decreases in the direction away from the vertex. -/
theorem hasFDerivAt_faceSq {p : EuclideanSpace ℝ (Fin 2)} (hD : p 1 + w * p 0 ≠ 0)
    (hs : p 0 + p 1 ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt (faceSq w K μ) L p ∧
      L p = -(K * Real.exp (μ * (p 0 / (p 0 + p 1)))) / (p 1 + w * p 0) := by
  have h0 := DiscTriangle.hasFDerivAt_coord p 0
  have h1 := DiscTriangle.hasFDerivAt_coord p 1
  refine ⟨_, hasFDerivAt_div (((((hasFDerivAt_div h0 (h0.add h1) hs).const_mul μ).exp.mul
    ((h0.const_sub 1).sub h1)).const_mul K).add (h0.const_mul w)) (h1.add (h0.const_mul w)) hD, ?_⟩
  simp
  generalize Real.exp (μ * (p 0 / (p 0 + p 1))) = R
  field_simp
  ring

attribute [local instance] isManifold_real

/-- The real coordinates of the half-plane. -/
def halfPlaneCoord (z : ℍ) : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr z

/-- The real coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfPlaneCoord :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ halfPlaneCoord := fun z =>
  (isLocalDiffeomorph_coe z).comp _ _
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)

/-- The standard orientation of the half-plane. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ :=
  (Manifold.Orientation.euclidean 2).comap halfPlaneCoord
    (isLocalDiffeomorph_halfPlaneCoord.contMDiff.of_le (by simp))
    fun z => (isLocalDiffeomorph_halfPlaneCoord z).bijective_mfderiv (by simp)

/-- A map of the plane to the upper half-plane with positive Jacobian determinant is smooth and
preserves the standard orientations. -/
theorem preservesAt_planeOrientation {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hH : ContDiffAt ℝ ∞ H p) (him : 0 < (H p).im)
    {L M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hL : HasFDerivAt (fun q => (H q).re) L p)
    (hM : HasFDerivAt (fun q => (H q).im) M p)
    (hdet : 0 < L (EuclideanSpace.single 0 1) * M (EuclideanSpace.single 1 1) -
      L (EuclideanSpace.single 1 1) * M (EuclideanSpace.single 0 1)) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun q => ofComplex (H q)) p ∧
      (Manifold.Orientation.euclidean 2).PreservesAt planeOrientation
        (fun q => ofComplex (H q)) p := by
  have hev : ∀ᶠ q in 𝓝 p, ((ofComplex (H q) : ℍ) : ℂ) = H q := by
    filter_upwards [hH.continuousAt.eventually
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)] with q hq
    exact ofComplex_apply_of_im_pos hq ▸ rfl
  have hGc : ContinuousAt (fun q => ofComplex (H q)) p :=
    ContinuousAt.comp (g := ofComplex) (contMDiffAt_ofComplex (n := 0) him).continuousAt
      hH.continuousAt
  have hGs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun q => ofComplex (H q)) p :=
    ((isLocalDiffeomorph_coe _).contMDiffAt_comp_iff_left hGc).1
      (hH.contMDiffAt.congr_of_eventuallyEq hev)
  refine ⟨hGs, ((Manifold.Orientation.euclidean 2).preserves_comap halfPlaneCoord _ _
    _).of_comp_left ?_
    ((isLocalDiffeomorph_halfPlaneCoord _).contMDiffAt.mdifferentiableAt (by simp))
    (hGs.mdifferentiableAt (by simp))⟩
  have hd := (hH.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (halfPlaneCoord ∘ fun q => ofComplex (H q))
      ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (fderiv ℝ H p)) p :=
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.comp p
      hd).congr_of_eventuallyEq
      (hev.mono fun q hq => congrArg Complex.orthonormalBasisOneI.repr hq)
  have eL : L = Complex.reCLM.comp (fderiv ℝ H p) :=
    hL.unique (Complex.reCLM.hasFDerivAt.comp p hd)
  have eM : M = Complex.imCLM.comp (fderiv ℝ H p) :=
    hM.unique (Complex.imCLM.hasFDerivAt.comp p hd)
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (mfderiv_eq_fderiv.trans hD.fderiv) ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simpa [LinearMap.toMatrix_apply, eL, eM] using hdet

/-- The smooth parametrisation in the coordinates of the plane. -/
def facePlane (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨faceRe w p, Real.sqrt (faceSq w K μ p - faceRe w p ^ 2)⟩

variable {w K μ}

/-- The smooth parametrisation in the coordinates of the plane preserves the orientation. -/
theorem preservesAt_facePlane (hw : 0 < w) (hK : 0 < K) {p : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 < p 1 + w * p 0) (hs : p 0 + p 1 ≠ 0) (hp : 0 < faceSq w K μ p - faceRe w p ^ 2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun q => ofComplex (facePlane w K μ q)) p ∧
      (Manifold.Orientation.euclidean 2).PreservesAt planeOrientation
        (fun q => ofComplex (facePlane w K μ q)) p := by
  have c0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q 0) p := by fun_prop
  have c1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q 1) p := by fun_prop
  have cRe : ContDiffAt ℝ ∞ (faceRe w) p :=
    (contDiffAt_const.mul c0).neg.div (c1.add (contDiffAt_const.mul c0)) hD.ne'
  have cSq : ContDiffAt ℝ ∞ (faceSq w K μ) p :=
    ((contDiffAt_const.mul ((contDiffAt_const.mul (c0.div (c0.add c1) hs)).exp.mul
      ((contDiffAt_const.sub c0).sub c1))).add (contDiffAt_const.mul c0)).div
        (c1.add (contDiffAt_const.mul c0)) hD.ne'
  have cIm := (cSq.sub (cRe.pow 2)).sqrt hp.ne'
  have cH : ContDiffAt ℝ ∞ (facePlane w K μ) p := by
    refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp p cRe).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p cIm).mul
        (contDiffAt_const (c := Complex.I)))).congr_of_eventuallyEq (.of_forall fun q => ?_)
    apply Complex.ext <;> simp [facePlane]
  obtain ⟨N, hN, hNp⟩ := hasFDerivAt_faceSq w K μ hD.ne' hs
  have hX := hasFDerivAt_faceRe w hD.ne'
  refine preservesAt_planeOrientation cH (Real.sqrt_pos.2 hp) hX
    ((hN.sub (hX.pow 2)).sqrt hp.ne') ?_
  have hlin : N p = p 0 * N (EuclideanSpace.single 0 1) + p 1 * N (EuclideanSpace.single 1 1) := by
    have hpe : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hpe]
    simp
  have hneg : N p < 0 :=
    hNp ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hK (Real.exp_pos _))) hD
  have hY : 0 < Real.sqrt (faceSq w K μ p - faceRe w p ^ 2) := Real.sqrt_pos.2 hp
  have key : 0 < (2 * Real.sqrt (faceSq w K μ p - faceRe w p ^ 2))⁻¹ *
      (w / (p 1 + w * p 0) ^ 2 * -N p) :=
    mul_pos (inv_pos.2 (by positivity)) (mul_pos (by positivity) (neg_pos.2 hneg))
  refine key.trans_eq ?_
  rw [hlin]
  simp
  field_simp
  ring

variable {κ : Fin 3 → ℝ}

/-- The formula in the coordinates of the plane gives the smooth parametrisation. -/
theorem facePlane_eq (hκ : ∀ i, 0 < κ i) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : planeToTriangle q ∈ idealTriangle) :
    facePlane (κ 1 ^ 2)⁻¹ (κ 2 ^ 2) (smoothExponent κ) q = smoothFace κ hκ ⟨_, hq⟩ := by
  have hk1 := hκ 1
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts ⟨_, hq⟩
  have hD : 0 < q 1 + (κ 1 ^ 2)⁻¹ * q 0 := by
    simp only [planeToTriangle_apply_zero, planeToTriangle_apply_one,
      planeToTriangle_apply_two] at h0 h1 h2 l0 l1 l2
    have := weighted_add_pos one_pos (inv_pos.2 (pow_pos hk1 2)) h2 h1 (by linarith)
    linarith
  rw [coe_smoothFace, stdTri_eq, rayFactor, kleinPoint, facePlane, faceRe, faceSq]
  simp only [planeToTriangle_apply_zero, planeToTriangle_apply_one, planeToTriangle_apply_two]
  congr 1
  rw [← Real.sqrt_sq hD.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hD.le]
  congr 1
  field_simp

/-- The smooth parametrisation of the standard ideal triangle is near every point, sides included,
the restriction of a smooth map of the plane which preserves the orientation. -/
theorem exists_preservesAt_smoothFace (hκ : ∀ i, 0 < κ i) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → ℍ, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ G p ∧
      (Manifold.Orientation.euclidean 2).PreservesAt planeOrientation G p ∧
      ∀ q, ∀ hq : planeToTriangle q ∈ idealTriangle, G q = smoothFace κ hκ ⟨_, hq⟩ := by
  have hk1 := hκ 1
  have hk2 := hκ 2
  obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts ⟨_, hp⟩
  simp only [planeToTriangle_apply_zero, planeToTriangle_apply_one,
      planeToTriangle_apply_two] at h0 h1 h2 l0 l1 l2
  have hD : 0 < p 1 + (κ 1 ^ 2)⁻¹ * p 0 := by
    have := weighted_add_pos one_pos (inv_pos.2 (pow_pos hk1 2)) h2 h1 (by linarith)
    linarith
  have him : 0 < (facePlane (κ 1 ^ 2)⁻¹ (κ 2 ^ 2) (smoothExponent κ) p).im := by
    rw [facePlane_eq hκ hp]
    exact (smoothFace κ hκ _).im_pos
  obtain ⟨hG, hGo⟩ := preservesAt_facePlane (μ := smoothExponent κ) (inv_pos.2 (pow_pos hk1 2))
    (pow_pos hk2 2) hD (by linarith) (Real.sqrt_pos.1 him)
  exact ⟨_, hG, hGo, fun q hq => by rw [facePlane_eq hκ hq, ofComplex_apply]⟩

end Teichmuller
