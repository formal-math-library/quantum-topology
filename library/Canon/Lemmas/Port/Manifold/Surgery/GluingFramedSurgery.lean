import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Sphere.ChartOrientation
import Canon.Lemmas.Port.Notions.Manifold.DehnFilling
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Port.Notions.Manifold.LensSpace.Orientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Integral surgery on a link in the three-sphere is surgery on a framed link

A surgery gluing along open tubes around a link, given through universal covers, is a surgery
gluing along the same tubes read as maps of the open solid torus into the sphere.

## Main results

* `Port.Link.IsSurgeryGluing.isFramedSurgeryGluing`
* `Port.Link.IsSurgeryGluing.isFramedSurgery`
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Port

/-- The universal cover of the open solid torus is a local diffeomorphism. -/
theorem SolidTorus.isLocalDiffeomorph_cover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ SolidTorus.cover := fun x => by
  refine isLocalDiffeomorphAt_of_injOn (U := Prod.fst ⁻¹' Ioo (x.1 - Real.pi) (x.1 + Real.pi))
    (isOpen_Ioo.preimage continuous_fst) SolidTorus.contMDiff_cover.contMDiffOn ?_
    (fun y _ => SolidTorus.bijective_differential_cover y)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rintro ⟨s, z⟩ ⟨hs₁, hs₂⟩ ⟨t, w⟩ ⟨ht₁, ht₂⟩ e
  simp only [SolidTorus.cover, Prod.mk.injEq] at e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.1
  have hp := Real.two_pi_pos
  have h₁ : (m : ℝ) < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    linarith
  have h₂ : (-1 : ℝ) < m := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    linarith
  norm_cast at h₁ h₂
  obtain rfl : m = 0 := by omega
  exact Prod.ext (by simpa using hm) e.2

end Port
