/-
Curves on the unit sphere of a finite-dimensional inner product space: smoothness and
non-vanishing of the differential, read in the ambient space.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Curves on a sphere

The unit sphere of an inner product space `E` of dimension `m + 1` is a manifold modelled on
`ℝ^m` (Mathlib, by stereographic charts).  A curve on the sphere is most easily written as a curve
in `E`; this file transfers smoothness and the non-vanishing of the velocity from `E` to the
sphere.

## Main results

* `Manifold.contMDiff_sphere_of_contDiff`: a smooth curve in `E` that stays on the unit sphere is
  smooth as a curve into the sphere; `Manifold.contMDiff_sphere_prod_of_contDiff` is the same for
  maps of two real variables.
* `Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero`: if the velocity in `E` of a differentiable
  curve on the sphere is non-zero, so is its differential as a map into the sphere.
* `Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero`: the converse.
* `Manifold.injective_mfderiv_coe_sphere`: the inclusion of the sphere is an immersion.
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)]

/-- A smooth curve in `E` with values in the unit sphere is a smooth curve into the sphere. -/
theorem contMDiff_sphere_of_contDiff {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (hmem : ∀ t, γ t ∈ sphere (0 : E) 1) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ (fun t => (⟨γ t, hmem t⟩ : sphere (0 : E) 1)) :=
  ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 hγ) hmem

/-- A smooth map of two real variables into `E` with values in the unit sphere is a smooth map
into the sphere. -/
theorem contMDiff_sphere_prod_of_contDiff {g : ℝ × ℝ → E} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ p, g p ∈ sphere (0 : E) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 m) ∞ (fun p => (⟨g p, hmem p⟩ : sphere (0 : E) 1)) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ g := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 hg
  exact ContMDiff.codRestrict_sphere h hmem

/-- The differential of the inclusion of the unit sphere into the ambient space is injective at
every point. -/
theorem injective_mfderiv_coe_sphere (v : sphere (0 : E) 1) :
    Function.Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) v) := by
  convert! injective_mvfderiv_subtypeVal_sphere v

/-- The differential of a curve on the sphere, followed by the inclusion of the sphere, is the
derivative of the curve in the ambient space. -/
theorem mfderiv_coe_sphere_comp {f : ℝ → sphere (0 : E) 1} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) f t) :
    fderiv ℝ (fun s => (f s : E)) t =
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) (f t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 m) f t) := by
  have hval : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) (f t) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp t hval hf

/-- A differentiable curve on the unit sphere whose velocity in the ambient space does not vanish
has a non-zero differential as a map into the sphere. -/
theorem mfderiv_sphere_ne_zero_of_deriv_ne_zero {f : ℝ → sphere (0 : E) 1} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) f t) (h : deriv (fun s => (f s : E)) t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 m) f t ≠ 0 := by
  intro h0
  apply h
  have h1 : fderiv ℝ (fun s => (f s : E)) t = 0 := by
    rw [mfderiv_coe_sphere_comp hf, h0]
    exact ContinuousLinearMap.comp_zero _
  rw [← fderiv_apply_one_eq_deriv, h1]
  rfl

/-- A differentiable curve on the unit sphere with non-zero differential has a non-zero velocity
in the ambient space. -/
theorem deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero {f : ℝ → sphere (0 : E) 1} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) f t) (h : mfderiv 𝓘(ℝ, ℝ) (𝓡 m) f t ≠ 0) :
    deriv (fun s => (f s : E)) t ≠ 0 := by
  intro h0
  apply h
  have h1 : fderiv ℝ (fun s => (f s : E)) t = 0 := by
    rw [← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
  rw [mfderiv_coe_sphere_comp hf] at h1
  refine ContinuousLinearMap.ext fun v => ?_
  apply injective_mfderiv_coe_sphere (f t)
  have h2 : (mfderiv (𝓡 m) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) (f t))
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 m) f t) v) = 0 := DFunLike.congr_fun h1 v
  rw [h2]
  exact (map_zero _).symm

end Manifold
