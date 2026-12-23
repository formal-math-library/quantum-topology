/-
Fibrewise rotations of the closed annulus.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Fibrewise rotations of the closed annulus
-/

section MappingClasses

open scoped Manifold ContDiff

namespace Surface.AnnulusSpin

open Set

/-- The fibrewise rotation of the closed annulus `Circle × [0, 1]` with angle function `φ`: the
circle at height `t` is rotated by the angle `φ t`. -/
noncomputable def rotation (φ : C(ℝ, ℝ)) : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 where
  toFun p := (p.1 * Circle.exp (φ p.2), p.2)
  invFun p := (p.1 * Circle.exp (-φ p.2), p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The formula for a fibrewise rotation. -/
theorem rotation_apply (φ : C(ℝ, ℝ)) (p : Circle × Icc (0 : ℝ) 1) :
    rotation φ p = (p.1 * Circle.exp (φ p.2), p.2) := rfl

/-- Fibrewise rotations compose by adding the angle functions. -/
theorem rotation_add (φ ψ : C(ℝ, ℝ)) : rotation (φ + ψ) = rotation φ * rotation ψ := by
  refine Homeomorph.ext fun p => ?_
  rw [Homeomorph.mul_apply, rotation_apply, rotation_apply, rotation_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp (φ p.2 + ψ p.2) = p.1 * Circle.exp (ψ p.2) * Circle.exp (φ p.2)
  rw [mul_assoc, ← Circle.exp_add, add_comm]

/-- A fibrewise rotation whose angles are all multiples of a full turn is the identity. -/
theorem rotation_eq_one {φ : C(ℝ, ℝ)} (h : ∀ t : Icc (0 : ℝ) 1, Circle.exp (φ t) = 1) :
    rotation φ = 1 := by
  refine Homeomorph.ext fun p => ?_
  rw [rotation_apply, h, mul_one]
  rfl

/-- The rotation with angle function zero is the identity. -/
theorem rotation_zero : rotation 0 = 1 :=
  rotation_eq_one fun t => by simp

/-- The inverse of a fibrewise rotation is the rotation by the opposite angles. -/
theorem rotation_inv (φ : C(ℝ, ℝ)) : (rotation φ)⁻¹ = rotation (-φ) := by
  rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, ← rotation_add, add_neg_cancel, rotation_zero]

/-- A family of fibrewise rotations whose angles depend smoothly on the parameter and the height
is smooth in the parameter and the point together. -/
theorem contMDiff_rotation_joint {Φ : ℝ → C(ℝ, ℝ)}
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => rotation (Φ p.1) p.2) := by
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡∂ 1) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => (p.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp ht
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => (p.1, (p.2.2 : ℝ))) :=
    contMDiff_fst.prodMk hv
  have hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => Φ q.1 q.2) := by
    have h2 := hΦ.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => Φ p.1 p.2.2) := hΦ'.comp hpair
  exact (hz.mul (contMDiff_circleExp.comp ha)).prodMk ht

/-- A fibrewise rotation with a smooth angle function is a smooth map. -/
theorem contMDiff_rotation {φ : C(ℝ, ℝ)} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (rotation φ) := by
  have h : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => ((0 : ℝ), p)) := contMDiff_const.prodMk contMDiff_id
  have h2 := (contMDiff_rotation_joint (Φ := fun _ => φ) (hφ.comp contDiff_snd)).comp h
  exact h2

end Surface.AnnulusSpin

end MappingClasses
