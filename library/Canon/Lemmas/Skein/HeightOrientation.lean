/-
Height changes of a thickened surface preserve the product orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.Height

/-!
# Height changes preserve orientation

For an oriented manifold `F`, the product `F × ℝ` carries the product orientation of the
orientation of `F` and a constant orientation of the line.  A self-map `(x, t) ↦ (x, h t)` of
`F × ℝ`, for a differentiable function `h` with positive derivative, preserves this orientation,
and so does its composite with any orientation-preserving map into `F × ℝ`.

## Main statements

* `Skein.Height.preserves_ofModel_real`: a real function with positive derivative preserves each
  constant orientation of the line.
* `Skein.Height.preserves_prodMap_id`: a height change with positive derivative preserves the
  product orientation of `F × ℝ`.
* `Skein.Height.preservesAt_prodMap_id_comp`: following an orientation-preserving map into `F × ℝ`
  by such a height change gives an orientation-preserving map.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein.Height

/-- The determinant of the derivative of a real function, as a linear map of the line, is its
derivative. -/
theorem det_fderiv_real (h : ℝ → ℝ) (t : ℝ) : (fderiv ℝ h t).det = deriv h t := by
  have h1 : (fderiv ℝ h t : ℝ →ₗ[ℝ] ℝ) = deriv h t • LinearMap.id := by
    ext
    simp [fderiv_eq_smul_deriv]
  rw [ContinuousLinearMap.det, h1, LinearMap.det_smul, LinearMap.det_id]
  simp

/-- A real function with positive derivative preserves each constant orientation of the line. -/
theorem preserves_ofModel_real (oR : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) {h : ℝ → ℝ}
    (hd : ∀ t, 0 < deriv h t) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)
      h := fun t =>
  Manifold.Orientation.preservesAt_ofModel_of_det_pos oR (by rw [det_fderiv_real]; exact hd t)

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F]

/-- A height change `(x, t) ↦ (x, h t)` of `F × ℝ` by a differentiable function with positive
derivative preserves the product of an orientation of `F` and a constant orientation of the
line. -/
theorem preserves_prodMap_id (o : Manifold.Orientation IF F)
    (oR : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hd : ∀ t, 0 < deriv h t) :
    (o.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves
      (o.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) (Prod.map (id : F → F) h) :=
  Manifold.Orientation.Preserves.prodMap (fun x => Manifold.Orientation.preservesAt_id o x)
    (preserves_ofModel_real oR hd) mdifferentiable_id hh.mdifferentiable

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold J 1 X]

/-- If a map `φ` into `F × ℝ` preserves orientation at a point where it is differentiable, so
does `φ` followed by a height change `(x, t) ↦ (x, h t)` with positive derivative: pushing a
coordinate ball of `F × ℝ` up or down gives a coordinate ball with the same orientation. -/
theorem preservesAt_prodMap_id_comp {oX : Manifold.Orientation J X}
    (o : Manifold.Orientation IF F) (oR : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hd : ∀ t, 0 < deriv h t) {φ : X → F × ℝ} {p : X}
    (hφ : oX.PreservesAt (o.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) φ p)
    (hφd : MDifferentiableAt J (IF.prod 𝓘(ℝ, ℝ)) φ p) :
    oX.PreservesAt (o.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR))
      (fun q => ((φ q).1, h (φ q).2)) p :=
  Manifold.Orientation.PreservesAt.comp (g := Prod.map (id : F → F) h)
    (preserves_prodMap_id o oR hh hd (φ p)) hφ
    ((mdifferentiableAt_id (I := IF)).prodMap' (hh (φ p).2).mdifferentiableAt) hφd

end Skein.Height
