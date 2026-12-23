/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# A diffeomorphism of `ℝ³` onto a lower half-space

The map `(x, y, z) ↦ (x, y, c - exp (-z))` is a smooth injective orientation-preserving map of
`ℝ³` onto the open half-space `z < c`.  Its inverse `(x, y, z) ↦ (x, y, -log (c - z))` is not
defined on all of `ℝ³`; for `η > 0` it is replaced by a smooth map of `ℝ³` which agrees with it
on the half-space `z ≤ c - η`.  With these maps a family of bands of `ℝ³` below the height
`c - η` is the image of a family of bands of `ℝ³` under a map whose range misses everything
above the height `c`.

## Main definitions

* `Skein.KauffmanSphere.lowerMap c`: the map `(x, y, z) ↦ (x, y, c - exp (-z))`.
* `Skein.KauffmanSphere.lowerInv c η`: a smooth map of `ℝ³` which inverts it on `z ≤ c - η`.

## Main results

* `Skein.KauffmanSphere.contDiff_lowerMap`, `Skein.KauffmanSphere.lowerMap_injective`,
  `Skein.KauffmanSphere.preserves_lowerMap`, `Skein.KauffmanSphere.lowerMap_apply_two_lt`.
* `Skein.KauffmanSphere.contDiff_lowerInv`, `Skein.KauffmanSphere.lowerMap_lowerInv`,
  `Skein.KauffmanSphere.injective_fderiv_lowerInv`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.KauffmanSphere

/-- The map `(x, y, z) ↦ (x, y, c - exp (-z))` of `ℝ³` onto the open half-space `z < c`. -/
def lowerMap (c : ℝ) (p : E3) : E3 :=
  !₂[p 0, p 1, c - Real.exp (-(p 2))]

/-- A positive smooth function of `z` which is `c - z` for `z ≤ c - η`. -/
def lowerGap (c η z : ℝ) : ℝ :=
  Real.smoothTransition ((c - z) * (2 / η) - 1) * (c - z) +
    (1 - Real.smoothTransition ((c - z) * (2 / η) - 1)) * (η / 2)

/-- A smooth map of `ℝ³` which inverts `lowerMap c` on the half-space `z ≤ c - η`:
`(x, y, z) ↦ (x, y, -log (c - z))` there. -/
def lowerInv (c η : ℝ) (p : E3) : E3 :=
  !₂[p 0, p 1, -Real.log (lowerGap c η (p 2))]

/-- The map `lowerMap c` is smooth. -/
theorem contDiff_lowerMap (c : ℝ) : ContDiff ℝ ∞ (lowerMap c) := by
  have h0 : ContDiff ℝ ∞ fun p : E3 => p 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun p : E3 => p 1 := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ ∞ fun p : E3 => p 2 := contDiff_piLp_apply 2
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact h0
  · exact h1
  · exact contDiff_const.sub (Real.contDiff_exp.comp h2.neg)

/-- The map `lowerMap c` is injective. -/
theorem lowerMap_injective (c : ℝ) : Injective (lowerMap c) := by
  intro p q h
  have h0 : p 0 = q 0 := by simpa [lowerMap] using congrFun (congrArg (⇑) h) 0
  have h1 : p 1 = q 1 := by simpa [lowerMap] using congrFun (congrArg (⇑) h) 1
  have h2 : p 2 = q 2 := by
    have := congrFun (congrArg (⇑) h) 2
    simpa [lowerMap] using this
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The values of `lowerMap c` lie below the height `c`. -/
theorem lowerMap_apply_two_lt (c : ℝ) (p : E3) : lowerMap c p 2 < c := by
  have : lowerMap c p 2 = c - Real.exp (-(p 2)) := by simp [lowerMap]
  rw [this]
  linarith [Real.exp_pos (-(p 2))]

/-- The derivative of `lowerMap c` at `p` in the direction `v`. -/
theorem fderiv_lowerMap_apply (c : ℝ) (p v : E3) :
    fderiv ℝ (lowerMap c) p v = !₂[v 0, v 1, Real.exp (-(p 2)) * v 2] := by
  have hd : DifferentiableAt ℝ (lowerMap c) p :=
    (contDiff_lowerMap c).differentiable (by simp) p
  have hc : ∀ k : Fin 3, HasDerivAt (fun t : ℝ => p k + t * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (p k)
  ext k
  fin_cases k
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 0
    simp only [lowerMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simpa using h1.unique (by simpa using hc 0)
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 1
    simp only [lowerMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simpa using h1.unique (by simpa using hc 1)
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 2
    simp only [lowerMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have hneg : HasDerivAt (fun t : ℝ => -(p 2 + t * v 2)) (-(v 2)) 0 := (hc 2).neg
    have h3 : HasDerivAt (fun t : ℝ => c - Real.exp (-(p 2 + t * v 2)))
        (-(Real.exp (-(p 2 + 0 * v 2)) * -(v 2))) 0 := (hneg.exp).const_sub c
    simpa using h1.unique h3

/-- The Jacobian determinant of `lowerMap c`. -/
theorem det_fderiv_lowerMap (c : ℝ) (p : E3) :
    (fderiv ℝ (lowerMap c) p).det = Real.exp (-(p 2)) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_lowerMap_apply]
  simp

/-- The map `lowerMap c` preserves the standard orientation of `ℝ³`. -/
theorem preserves_lowerMap (c : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (lowerMap c) := fun z =>
  Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
    rw [det_fderiv_lowerMap]
    exact Real.exp_pos _)

/-- The function `lowerGap c η` is positive. -/
theorem lowerGap_pos (c : ℝ) {η : ℝ} (hη : 0 < η) (z : ℝ) : 0 < lowerGap c η z := by
  unfold lowerGap
  set s := Real.smoothTransition ((c - z) * (2 / η) - 1) with hs
  have h0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have h1 : s ≤ 1 := Real.smoothTransition.le_one _
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    positivity
  · have hpos : 0 < (c - z) * (2 / η) - 1 := by
      by_contra hcon
      rw [hs, Real.smoothTransition.zero_of_nonpos (not_lt.1 hcon)] at h
      exact lt_irrefl _ h
    have hcz : 0 < c - z := by
      by_contra hcon
      have : (c - z) * (2 / η) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (by positivity)
      linarith
    have h2 : 0 ≤ (1 - s) * (η / 2) := mul_nonneg (by linarith) (by positivity)
    have h3 : 0 < s * (c - z) := mul_pos h hcz
    linarith

/-- The function `lowerGap c η` is `c - z` for `z ≤ c - η`. -/
theorem lowerGap_of_le (c : ℝ) {η : ℝ} (hη : 0 < η) {z : ℝ} (hz : z ≤ c - η) :
    lowerGap c η z = c - z := by
  unfold lowerGap
  have h1 : 1 ≤ (c - z) * (2 / η) - 1 := by
    have : η * (2 / η) = 2 := by field_simp
    have h2 : η * (2 / η) ≤ (c - z) * (2 / η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  rw [Real.smoothTransition.one_of_one_le h1]
  ring

/-- The function `lowerGap c η` is smooth. -/
theorem contDiff_lowerGap (c η : ℝ) : ContDiff ℝ ∞ (lowerGap c η) := by
  have hs : ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition ((c - z) * (2 / η) - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).mul contDiff_const).sub contDiff_const)
  exact (hs.mul (contDiff_const.sub contDiff_id)).add
    ((contDiff_const.sub hs).mul contDiff_const)

/-- The map `lowerInv c η` is smooth. -/
theorem contDiff_lowerInv (c : ℝ) {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (lowerInv c η) := by
  have h0 : ContDiff ℝ ∞ fun p : E3 => p 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun p : E3 => p 1 := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ ∞ fun p : E3 => p 2 := contDiff_piLp_apply 2
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact h0
  · exact h1
  · exact (((contDiff_lowerGap c η).comp h2).log fun p => (lowerGap_pos c hη _).ne').neg

/-- The map `lowerMap c` undoes `lowerInv c η` on the half-space `z ≤ c - η`. -/
theorem lowerMap_lowerInv (c : ℝ) {η : ℝ} (hη : 0 < η) {p : E3} (hp : p 2 ≤ c - η) :
    lowerMap c (lowerInv c η p) = p := by
  have hpos : 0 < c - p 2 := by linarith
  ext k
  fin_cases k
  · simp [lowerMap, lowerInv]
  · simp [lowerMap, lowerInv]
  · simp [lowerMap, lowerInv, lowerGap_of_le c hη hp, Real.exp_log hpos]

/-- The derivative of `lowerInv c η` is injective at the points of the open half-space
`z < c - η`. -/
theorem injective_fderiv_lowerInv (c : ℝ) {η : ℝ} (hη : 0 < η) {p : E3} (hp : p 2 < c - η) :
    Injective (fderiv ℝ (lowerInv c η) p) := by
  have hev : (fun q => lowerMap c (lowerInv c η q)) =ᶠ[nhds p] id := by
    have hopen : IsOpen {q : E3 | q 2 < c - η} :=
      isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact lowerMap_lowerInv c hη (le_of_lt hq)
  have hf : DifferentiableAt ℝ (lowerInv c η) p :=
    (contDiff_lowerInv c hη).differentiable (by simp) p
  have hg : DifferentiableAt ℝ (lowerMap c) (lowerInv c η p) :=
    (contDiff_lowerMap c).differentiable (by simp) _
  have h3 : fderiv ℝ (fun q => lowerMap c (lowerInv c η q)) p =
      (fderiv ℝ (lowerMap c) (lowerInv c η p)).comp (fderiv ℝ (lowerInv c η) p) :=
    fderiv_comp p hg hf
  rw [hev.fderiv_eq, fderiv_id] at h3
  intro v w hvw
  have key : ∀ u, fderiv ℝ (lowerMap c) (lowerInv c η p) (fderiv ℝ (lowerInv c η) p u) = u :=
    fun u => (DFunLike.congr_fun h3 u).symm
  rw [← key v, ← key w, hvw]

end Skein.KauffmanSphere
