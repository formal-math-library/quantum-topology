import Canon.Other.Proofs.Knot.Surface.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Lemmas.Skein.MobiusLineBundle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The core of the Möbius band as a marked diagram

The core reverses the orientation of the band and has no crossings.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Module

namespace Canon.MobiusBand

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- The velocity of the circle parametrised by `exp 2πit` vanishes nowhere. -/
theorem mfderiv_circleExp_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ) ≠ 0 := fun h0 => by
  let v : Circle → ℂ := Subtype.val
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ v := contMDiff_coe_sphere
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
      (n := ∞) (by simp)
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (v ∘ fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ)
      = 0 := by
    rw [mfderiv_comp t (hv.mdifferentiableAt (by simp)) hd]
    exact (congrArg (fun w => mfderiv (𝓡 1) 𝓘(ℝ, ℂ) v _ w) h0).trans
      (ContinuousLinearMap.map_zero _)
  rw [mfderiv_eq_fderiv] at hc
  have he : HasDerivAt (fun u : ℝ => (Circle.exp (2 * π * u) : ℂ))
      ((Circle.exp (2 * π * t) : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I)) t := by
    simpa [Circle.coe_exp] using
      (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp
  have h1 : deriv (fun u : ℝ => (Circle.exp (2 * π * u) : ℂ)) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv]
    exact hc
  rw [he.deriv] at h1
  simp [Real.pi_ne_zero] at h1

/-- The core of the band as a diagram without crossings: its direction across itself comes back
reversed, so it reverses orientation. -/
def coreDiagram : MarkedDiagram (𝓡 2) MobiusBand.Space where
  numComponents := 1
  curve _ t := flatten (Circle.exp (2 * π * t), 0)
  IsMarked _ _ := False
  finrank_eq := finrank_euclideanSpace_fin
  smooth _ := contMDiff_flatten.comp
    ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const)
  periodic _ t := congrArg (fun z => flatten (z, (0 : ℂ)))
    (SimpleClosedCurve.periodic_circleExp_two_pi t)
  velocity_ne_zero _ t h := by
    let c := fun u : ℝ => flatten (Circle.exp (2 * π * u), (0 : ℂ))
    have hc : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c := contMDiff_flatten.comp
      ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const)
    refine mfderiv_circleExp_ne_zero t ?_
    show mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ) = 0
    rw [show (fun u : ℝ => Circle.exp (2 * π * u)) = base ∘ c from
      funext fun u => (base_flatten (Circle.exp (2 * π * u), (0 : ℂ))).symm,
      mfderiv_comp t (contMDiff_base.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
    exact (congrArg (fun w => mfderiv (𝓡 2) (𝓡 1) base (c t) w) h).trans
      (ContinuousLinearMap.map_zero _)
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  no_triple p q _ h _ := .inl ⟨Subsingleton.elim _ _,
    SimpleClosedCurve.circleExp_two_pi_injective_mod
      ((base_flatten _).symm.trans ((congrArg base h).trans (base_flatten _)))⟩
  transverse p q h hne := absurd ⟨Subsingleton.elim _ _,
    SimpleClosedCurve.circleExp_two_pi_injective_mod
      ((base_flatten _).symm.trans ((congrArg base h).trans (base_flatten _)))⟩ hne
  marked_symm _ _ h := h
  marked_congr _ _ _ _ _ _ h := h
  marked_double _ _ h := h.elim

end Canon.MobiusBand
