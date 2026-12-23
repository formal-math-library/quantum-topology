import Canon.Lemmas.PlanarAlgebra.Sphere.Networks
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The plane in the sphere
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace PlanarAlgebra

/-- The stereographic projection from the point at infinity. -/
def ofSphere (x : TwoSphere) : ℂ :=
  ⟨x.1 0 / (1 - x.1 2), x.1 1 / (1 - x.1 2)⟩

/-- The coordinates of a point of the plane in the sphere. -/
theorem coe_toSphere (z : ℂ) : ((toSphere z : TwoSphere) : EuclideanSpace ℝ (Fin 3)) =
    (‖z‖ ^ 2 + 1)⁻¹ • !₂[2 * z.re, 2 * z.im, ‖z‖ ^ 2 - 1] :=
  rfl

/-- The distance from the height of the point at infinity. -/
theorem toSphere_two (z : ℂ) : 1 - (toSphere z).1 2 = 2 * (‖z‖ ^ 2 + 1)⁻¹ := by
  have h : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [coe_toSphere]
  simp
  field_simp
  ring

/-- Stereographic projection takes a point of the plane back. -/
theorem ofSphere_toSphere (z : ℂ) : ofSphere (toSphere z) = z := by
  have h : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  apply Complex.ext
  · rw [ofSphere, toSphere_two, coe_toSphere]
    simp
    field_simp
  · rw [ofSphere, toSphere_two, coe_toSphere]
    simp
    field_simp

/-- The plane does not contain the point at infinity. -/
theorem toSphere_ne_infinity (z : ℂ) : toSphere z ≠ infinity := fun h => by
  have h1 := toSphere_two z
  rw [h] at h1
  have h2 : 2 * (‖z‖ ^ 2 + 1)⁻¹ ≠ 0 := by positivity
  exact h2 (h1.symm.trans (by simp [infinity]))

/-- The equation of the sphere. -/
theorem sum_sq (x : TwoSphere) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa [sq_abs] using h

/-- Only the point at infinity has this height. -/
theorem two_ne_one {x : TwoSphere} (hx : x ≠ infinity) : 1 - x.1 2 ≠ 0 := fun h => hx <| by
  have h1 := sum_sq x
  have h2 : x.1 2 = 1 := by linarith
  rw [h2] at h1
  have h3 : x.1 0 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  have h4 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [infinity, h2, h3, h4]

/-- A point of the sphere other than infinity is given by its stereographic projection. -/
theorem toSphere_ofSphere {x : TwoSphere} (hx : x ≠ infinity) : toSphere (ofSphere x) = x := by
  have h0 := two_ne_one hx
  have h1 := sum_sq x
  have h2 : ‖ofSphere x‖ ^ 2 + 1 = 2 / (1 - x.1 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, ofSphere]
    field_simp
    linear_combination h1
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [coe_toSphere, h2]
  have h3 : ‖ofSphere x‖ ^ 2 - 1 = 2 / (1 - x.1 2) - 2 := by linarith
  rw [h3]
  fin_cases i
  · simp [ofSphere]
    field_simp
  · simp [ofSphere]
    field_simp
  · simp
    field_simp
    ring

/-- Different points of the plane are different points of the sphere. -/
theorem toSphere_injective : Function.Injective toSphere :=
  Function.LeftInverse.injective ofSphere_toSphere

/-- The plane is the sphere without the point at infinity. -/
theorem range_toSphere : range toSphere = {infinity}ᶜ := by
  ext x
  exact ⟨fun ⟨z, h⟩ => h ▸ toSphere_ne_infinity z, fun h => ⟨_, toSphere_ofSphere h⟩⟩

/-- The plane lies smoothly in the sphere. -/
theorem contMDiff_toSphere : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (f := fun z : ℂ => (toSphere z : EuclideanSpace ℝ (Fin 3)))
    (contMDiff_iff_contDiff.2 ?_) fun z => (toSphere z).2
  have h1 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h3 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  refine ((h1.add contDiff_const).inv fun z => by positivity).smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul h2
  · exact contDiff_const.mul h3
  · exact h1.sub contDiff_const

/-- Stereographic projection is smooth away from the point at infinity. -/
theorem contMDiffOn_ofSphere : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ofSphere {infinity}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have h0 : ∀ i, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i / (1 - x 2))
      {x | 1 - x 2 ≠ 0} := fun i =>
    (h i).contDiffOn.div (contDiff_const.sub (h 2)).contDiffOn fun x hx => hx
  have h1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      (⟨x 0 / (1 - x 2), x 1 / (1 - x 2)⟩ : ℂ)) {x | 1 - x 2 ≠ 0} :=
    Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn ((h0 0).prodMk (h0 1))
  exact (contMDiffOn_iff_contDiffOn.2 h1).comp contMDiff_coe_sphere.contMDiffOn
    fun x hx => two_ne_one hx

/-- The plane in the sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toSphere : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ toSphere := fun z =>
  ⟨{  toFun := toSphere
      invFun := ofSphere
      source := univ
      target := {infinity}ᶜ
      map_source' := fun z _ => toSphere_ne_infinity z
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => ofSphere_toSphere z
      right_inv' := fun _ => toSphere_ofSphere
      open_source := isOpen_univ
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := contMDiff_toSphere.contMDiffOn
      contMDiffOn_invFun := contMDiffOn_ofSphere }, mem_univ z, fun _ _ => rfl⟩

/-- The plane is an open part of the sphere. -/
theorem isOpenEmbedding_toSphere : IsOpenEmbedding toSphere :=
  .of_continuous_injective_isOpenMap contMDiff_toSphere.continuous toSphere_injective
    isLocalDiffeomorph_toSphere.isOpenMap

/-- The sphere is the plane with a point at infinity. -/
def sphereEquiv : OnePoint ℂ ≃ₜ TwoSphere :=
  OnePoint.equivOfIsEmbeddingOfRangeEq infinity toSphere isOpenEmbedding_toSphere.isEmbedding
    range_toSphere

/-- The homeomorphism takes the points of the plane to their places in the sphere. -/
theorem sphereEquiv_coe (z : ℂ) : sphereEquiv z = toSphere z :=
  rfl

/-- The homeomorphism takes the point at infinity to the point at infinity. -/
theorem sphereEquiv_infty : sphereEquiv OnePoint.infty = infinity :=
  rfl

end PlanarAlgebra
