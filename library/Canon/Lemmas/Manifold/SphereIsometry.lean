/-
Linear isometries of an inner product space as diffeomorphisms of its unit sphere, and the
differential of a function on the sphere that is the restriction of a function of the ambient
space.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Complex.Circle

/-!
# Isometries of the unit sphere

A linear isometry `A` of a finite-dimensional real inner product space `E` maps the unit sphere to
itself, and the restriction is a diffeomorphism of the sphere for Mathlib's manifold structure.
This gives a supply of diffeomorphisms of the 3-sphere (rotations, reflections) for tests of
notions that are meant to be invariant under diffeomorphisms.

The file also computes the differential of the restriction to the sphere of a differentiable
function of the ambient space: it is the Fréchet derivative restricted to the tangent space, and
every vector orthogonal to the base point is the image of a tangent vector.

## Main definitions and results

* `Manifold.sphereEquiv A`, `Manifold.sphereDiffeomorph A`: the restriction of a linear isometry
  to the unit sphere, as a bijection and as a diffeomorphism.
* `Manifold.mfderiv_comp_coe_sphere`, `Manifold.exists_mfderiv_coe_sphere_eq`: the differential of
  a restricted function.
* `Manifold.rotLastTwo θ`: the rotation `(z₁, z₂) ↦ (z₁, θ z₂)` of `ℝ⁴ = ℂ²`, for `θ` on the unit
  circle.
* `Manifold.swapZeroTwo`, `Manifold.swapPairs`: two permutations of the coordinates of `ℝ⁴`.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Euclidean space `ℝⁿ⁺¹` has dimension `n + 1`, in the form that the manifold structure of
its unit sphere asks for.  It is not a global instance: declare it a local instance to state
results about `sphereDiffeomorph` on the sphere of `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem fact_finrank_euclideanSpace_succ (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The restriction of a linear isometry of an inner product space to its unit sphere, as a
bijection of the sphere. -/
def sphereEquiv (A : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ sphere (0 : E) 1 where
  toFun x := ⟨A x, by simp⟩
  invFun x := ⟨A.symm x, by simp⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- The restriction of a linear isometry to the sphere acts on a point as the isometry does. -/
@[simp] theorem coe_sphereEquiv (A : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) :
    (sphereEquiv A x : E) = A x := rfl

/-- The inverse of the restriction of a linear isometry is the restriction of its inverse. -/
theorem sphereEquiv_symm (A : E ≃ₗᵢ[ℝ] E) : (sphereEquiv A).symm = sphereEquiv A.symm := rfl

/-- The restriction of a linear isometry to the unit sphere is an analytic map of the sphere. -/
theorem contMDiff_sphereEquiv {n : ℕ} [Fact (finrank ℝ E = n + 1)] (A : E ≃ₗᵢ[ℝ] E) :
    ContMDiff (𝓡 n) (𝓡 n) ω (sphereEquiv A) := by
  have h : ContMDiff (𝓡 n) 𝓘(ℝ, E) ω (fun x : sphere (0 : E) 1 => A (x : E)) :=
    A.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere (fun x => by simp)

/-- The restriction of a linear isometry to the unit sphere, as a diffeomorphism of the sphere. -/
def sphereDiffeomorph {n : ℕ} [Fact (finrank ℝ E = n + 1)] (A : E ≃ₗᵢ[ℝ] E) :
    sphere (0 : E) 1 ≃ₘ^ω⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1 where
  toEquiv := sphereEquiv A
  contMDiff_toFun := contMDiff_sphereEquiv A
  contMDiff_invFun := contMDiff_sphereEquiv A.symm

/-- The diffeomorphism of the sphere induced by a linear isometry acts on a point as the isometry
does. -/
@[simp] theorem coe_sphereDiffeomorph {n : ℕ} [Fact (finrank ℝ E = n + 1)] (A : E ≃ₗᵢ[ℝ] E)
    (x : sphere (0 : E) 1) : (sphereDiffeomorph (n := n) A x : E) = A x := rfl

/-- The inverse of the diffeomorphism of the sphere induced by a linear isometry acts on a point
as the inverse isometry does. -/
@[simp] theorem coe_sphereDiffeomorph_symm {n : ℕ} [Fact (finrank ℝ E = n + 1)] (A : E ≃ₗᵢ[ℝ] E)
    (x : sphere (0 : E) 1) : ((sphereDiffeomorph (n := n) A).symm x : E) = A.symm x := rfl

/-- The inclusion of the unit sphere into the ambient space is differentiable at every point. -/
theorem mdifferentiableAt_coe_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)] (x : sphere (0 : E) 1) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
  (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero

/-- The differential at `x` of the restriction to the unit sphere of a function `g` of the ambient
space is the Fréchet derivative of `g` at `x` composed with the differential of the inclusion. -/
theorem mfderiv_comp_coe_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)] (g : E → F)
    (x : sphere (0 : E) 1) (hg : DifferentiableAt ℝ g x) :
    mfderiv (𝓡 n) 𝓘(ℝ, F) (fun y : sphere (0 : E) 1 => g y) x =
      (fderiv ℝ g x).comp (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x) := by
  have h1 := mdifferentiableAt_coe_sphere (n := n) x
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g (x : E) := hg.mdifferentiableAt
  have := mfderiv_comp x h2 h1
  rw [mfderiv_eq_fderiv] at this
  exact this

/-- Every vector of the ambient space that is orthogonal to a point `x` of the unit sphere is the
image of a tangent vector of the sphere at `x` under the differential of the inclusion. -/
theorem exists_mfderiv_coe_sphere_eq {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (x : sphere (0 : E) 1) {w : E} (hw : inner ℝ (x : E) w = 0) :
    ∃ u : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x u = w := by
  have h := range_mvfderiv_subtypeVal (n := n) x
  have hw' : w ∈ (ℝ ∙ (x : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hw
  rw [← h] at hw'
  obtain ⟨u, hu⟩ := hw'
  exact ⟨u, hu⟩

/-- For a function `g` of the ambient space that is differentiable at the point `x` of the unit
sphere and a vector `w` orthogonal to `x`, some tangent vector of the sphere at `x` is sent by the
differential of the restriction of `g` to the derivative of `g` at `x` in the direction `w`. -/
theorem exists_mfderiv_comp_coe_sphere_eq {n : ℕ} [Fact (finrank ℝ E = n + 1)] (g : E → F)
    (x : sphere (0 : E) 1) (hg : DifferentiableAt ℝ g x) {w : E} (hw : inner ℝ (x : E) w = 0) :
    ∃ u : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) 𝓘(ℝ, F) (fun y : sphere (0 : E) 1 => g y) x u = fderiv ℝ g x w := by
  obtain ⟨u, hu⟩ := exists_mfderiv_coe_sphere_eq (n := n) x hw
  refine ⟨u, ?_⟩
  rw [mfderiv_comp_coe_sphere (n := n) g x hg]
  change fderiv ℝ g x (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x u) = _
  rw [hu]

/-- The linear map of `ℝ⁴` that fixes the first two coordinates and rotates the plane of the
last two by the unit complex number `θ`: in complex coordinates `z₁ = x₀ + i x₁`,
`z₂ = x₂ + i x₃` it is `(z₁, z₂) ↦ (z₁, θ z₂)`. -/
def rotLastTwoLinear (θ : Circle) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 0, x 1, (θ : ℂ).re * x 2 - (θ : ℂ).im * x 3, (θ : ℂ).im * x 2 + (θ : ℂ).re * x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The rotation of the last two coordinates preserves the Euclidean norm. -/
theorem norm_rotLastTwoLinear (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖rotLastTwoLinear θ x‖ = ‖x‖ := by
  have h : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe θ
    rw [Complex.normSq_apply] at this
    nlinarith [this]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_four, rotLastTwoLinear, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [h]

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` of `ℝ⁴ = ℂ²` by a unit complex number `θ`, as a linear
isometry of `ℝ⁴`.  It fixes the plane `z₂ = 0` pointwise. -/
def rotLastTwo (θ : Circle) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotLastTwoLinear θ, norm_rotLastTwoLinear θ⟩ rfl

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` fixes the coordinate `x₀`. -/
@[simp] theorem rotLastTwo_apply_zero (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    rotLastTwo θ x 0 = x 0 := rfl

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` fixes the coordinate `x₁`. -/
@[simp] theorem rotLastTwo_apply_one (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    rotLastTwo θ x 1 = x 1 := rfl

/-- The coordinate `x₂` of the image under the rotation `(z₁, z₂) ↦ (z₁, θ z₂)`. -/
@[simp] theorem rotLastTwo_apply_two (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    rotLastTwo θ x 2 = (θ : ℂ).re * x 2 - (θ : ℂ).im * x 3 := rfl

/-- The coordinate `x₃` of the image under the rotation `(z₁, z₂) ↦ (z₁, θ z₂)`. -/
@[simp] theorem rotLastTwo_apply_three (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    rotLastTwo θ x 3 = (θ : ℂ).im * x 2 + (θ : ℂ).re * x 3 := rfl

/-- In complex coordinates the rotation multiplies `z₂ = x₂ + i x₃` by `θ`. -/
theorem rotLastTwo_complex (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    (⟨rotLastTwo θ x 2, rotLastTwo θ x 3⟩ : ℂ) = θ * ⟨x 2, x 3⟩ := by
  apply Complex.ext
  · simp
  · simp
    ring

/-- The rotation by `1` is the identity. -/
@[simp] theorem rotLastTwo_one_apply (x : EuclideanSpace ℝ (Fin 4)) : rotLastTwo 1 x = x := by
  ext i
  fin_cases i <;> simp

/-- Rotating by `θ'` and then by `θ` is rotating by `θ * θ'`. -/
theorem rotLastTwo_mul_apply (θ θ' : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    rotLastTwo (θ * θ') x = rotLastTwo θ (rotLastTwo θ' x) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The inverse of the rotation by `θ` is the rotation by `θ⁻¹`. -/
theorem rotLastTwo_symm_apply (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    (rotLastTwo θ).symm x = rotLastTwo θ⁻¹ x := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← rotLastTwo_mul_apply, mul_inv_cancel,
    rotLastTwo_one_apply]

/-- The rotation `(z₁, z₂) ↦ (z₁, θ z₂)` fixes every point with `z₂ = 0`. -/
theorem rotLastTwo_apply_of_eq_zero (θ : Circle) {x : EuclideanSpace ℝ (Fin 4)}
    (h2 : x 2 = 0) (h3 : x 3 = 0) : rotLastTwo θ x = x := by
  ext i
  fin_cases i <;> simp [h2, h3]

/-- The image of a set under the diffeomorphism of the sphere induced by a linear isometry is the
preimage of the set under the diffeomorphism induced by the inverse isometry. -/
theorem sphereDiffeomorph_image {n : ℕ} [Fact (finrank ℝ E = n + 1)] (A : E ≃ₗᵢ[ℝ] E)
    (s : Set (sphere (0 : E) 1)) :
    sphereDiffeomorph (n := n) A '' s = {x | sphereDiffeomorph (n := n) A.symm x ∈ s} :=
  (sphereDiffeomorph (n := n) A).toEquiv.image_eq_preimage_symm s

/-- The linear isometry of `ℝ⁴` that exchanges the coordinates `x₀` and `x₂`. -/
def swapZeroTwo : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2)

/-- The coordinates of the image of a point under the exchange of `x₀` and `x₂`. -/
theorem swapZeroTwo_apply (x : EuclideanSpace ℝ (Fin 4)) :
    swapZeroTwo x = !₂[x 2, x 1, x 0, x 3] := by
  ext i
  fin_cases i <;> simp [swapZeroTwo, LinearIsometryEquiv.piLpCongrLeft_apply] <;> rfl

/-- The exchange of `x₀` and `x₂` is its own inverse. -/
theorem swapZeroTwo_symm : swapZeroTwo.symm = swapZeroTwo := by
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [swapZeroTwo_apply]

/-- The linear isometry of `ℝ⁴` that exchanges the coordinates `x₀`, `x₁` with `x₂`, `x₃`: in
complex coordinates, `(z₁, z₂) ↦ (z₂, z₁)`. -/
def swapPairs : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2 * Equiv.swap 1 3)

/-- The coordinates of the image of a point under the exchange of the two pairs of
coordinates. -/
theorem swapPairs_apply (x : EuclideanSpace ℝ (Fin 4)) :
    swapPairs x = !₂[x 2, x 3, x 0, x 1] := by
  ext i
  fin_cases i <;> simp [swapPairs, LinearIsometryEquiv.piLpCongrLeft_apply] <;> rfl

/-- The exchange of the two pairs of coordinates is its own inverse. -/
theorem swapPairs_symm : swapPairs.symm = swapPairs := by
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [swapPairs_apply]

end Manifold
