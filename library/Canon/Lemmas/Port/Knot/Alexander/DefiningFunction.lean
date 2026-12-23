import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Surfaces in space cut out by a function

A compact surface in `ℂ × ℝ` is handled through a defining function: a smooth function on a
neighbourhood whose zeros there are the surface and whose differential vanishes nowhere on it. A
critical point of the height on the surface is a point at which the differential vanishes on
horizontal vectors. A projection whose differential is injective on the tangent planes is injective
on the surface near each point.

## Main definitions

* `Port.Alexander.DefiningFunction`
* `Port.Alexander.DefiningFunction.IsCritical`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Port.Alexander

/-- A smooth function on a neighbourhood of a set whose zeros there are the set and whose
differential vanishes nowhere on it. -/
structure DefiningFunction (S : Set (ℂ × ℝ)) where
  /-- The function. -/
  toFun : ℂ × ℝ → ℝ
  /-- The neighbourhood on which it is used. -/
  dom : Set (ℂ × ℝ)
  isOpen_dom : IsOpen dom
  subset_dom : S ⊆ dom
  contDiffOn : ContDiffOn ℝ ∞ toFun dom
  mem_iff : ∀ x ∈ dom, x ∈ S ↔ toFun x = 0
  fderiv_ne_zero : ∀ x ∈ S, fderiv ℝ toFun x ≠ 0

namespace DefiningFunction

variable {S : Set (ℂ × ℝ)} (u : DefiningFunction S)

/-- The height is critical on the surface at the point. -/
def IsCritical (x : ℂ × ℝ) : Prop := ∀ a : ℂ, fderiv ℝ u.toFun x (a, 0) = 0

/-- The function is smooth near every point of the surface. -/
lemma contDiffAt {x : ℂ × ℝ} (hx : x ∈ u.dom) : ContDiffAt ℝ ∞ u.toFun x :=
  u.contDiffOn.contDiffAt (u.isOpen_dom.mem_nhds hx)

/-- The differential of the function is continuous on the neighbourhood. -/
lemma continuousOn_fderiv : ContinuousOn (fderiv ℝ u.toFun) u.dom :=
  (u.contDiffOn.fderiv_of_isOpen (m := ∞) u.isOpen_dom (by simp)).continuousOn

/-- At a critical point the differential does not vanish on the vertical vector. -/
lemma vertical_ne_zero {x : ℂ × ℝ} (hx : x ∈ S) (h : u.IsCritical x) :
    fderiv ℝ u.toFun x (0, 1) ≠ 0 := fun h0 => u.fderiv_ne_zero x hx <| by
  refine ContinuousLinearMap.ext fun v => ?_
  have e : v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, h, h0]
  simp

/-- The defining function of the image under a diffeomorphism of space. -/
def map (Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : DefiningFunction (Φ '' S) where
  toFun y := u.toFun (Φ.symm y)
  dom := Φ '' u.dom
  isOpen_dom := Φ.toHomeomorph.isOpenMap _ u.isOpen_dom
  subset_dom := image_mono u.subset_dom
  contDiffOn := u.contDiffOn.comp Φ.symm.contDiff.contDiffOn fun y ⟨x, hx, e⟩ => by
    rw [← e, Φ.symm_apply_apply]; exact hx
  mem_iff := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Φ.symm_apply_apply, ← u.mem_iff x hx]
    exact Φ.injective.mem_set_image
  fderiv_ne_zero := by
    rintro _ ⟨x, hx, rfl⟩ h0
    refine u.fderiv_ne_zero x hx ?_
    have hd : HasFDerivAt u.toFun (fderiv ℝ u.toFun x) x :=
      ((u.contDiffAt (u.subset_dom hx)).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun y => u.toFun (Φ.symm y))
        ((fderiv ℝ u.toFun x).comp (fderiv ℝ Φ.symm (Φ x))) (Φ x) := by
      refine HasFDerivAt.comp (Φ x) ?_ (Φ.symm.contDiff.differentiable (by simp) _).hasFDerivAt
      rw [Φ.symm_apply_apply]; exact hd
    have h2 : HasFDerivAt (fun z => u.toFun (Φ.symm (Φ z))) (fderiv ℝ u.toFun x) x := by
      simpa only [Φ.symm_apply_apply] using hd
    rw [h1.fderiv] at h0
    have h3 := HasFDerivAt.comp x h1 (Φ.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [h2.unique h3, h0, ContinuousLinearMap.zero_comp]

end DefiningFunction

end Port.Alexander

end
