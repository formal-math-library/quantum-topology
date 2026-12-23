/-
The twist of the unit sphere of three-space about its polar axis, as a diffeomorphism.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.QuantumRep.InfiniteImage.AxisTwist
import Canon.Manifold.Orientation.Sphere

/-!
# The twist of the sphere about its polar axis

The twist `Surface.axisTwist θ` of three-space turns the plane at height `t` about the first
coordinate axis by the angle `θ t`.  It preserves the unit sphere, and for a smooth angle
function `θ` its restriction is a diffeomorphism of the sphere: the circle of latitude at height
`t` is turned by the angle `θ t`.  Where the angle is a multiple of a full turn the twist is the
identity, and a twist which is the identity near some point preserves the standard orientation
of the sphere, since the sphere is connected.

## Main definitions and results

* `Surface.axisTwist_of_cos_eq_one`, `Surface.axisTwist_of_eq_pi`: the twist of three-space
  where the angle is a multiple of a full turn, and where it is a half turn;
  `Surface.twistAngle_zero`: the angle of a full twist at height `0` is a half turn.
* `Manifold.sphereAxisTwist θ hθ`: the twist of the unit sphere of three-space about the polar
  axis, with the smooth angle function `θ`, as a diffeomorphism.
* `Manifold.sphereAxisTwist_eventuallyEq_id`: it is the identity near a point around whose
  height the angle is a multiple of a full turn.
* `Manifold.preserves_sphereAxisTwist`: it then preserves the standard orientation.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Surface

/-- The twist of three-space about the first axis fixes the points at whose height the angle is
a multiple of a full turn. -/
theorem axisTwist_of_cos_eq_one {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : Real.cos (θ (p 0)) = 1) : axisTwist θ p = p := by
  have hs : Real.sin (θ (p 0)) = 0 := by
    have h1 := Real.sin_sq_add_cos_sq (θ (p 0))
    rw [h] at h1
    nlinarith
  ext i
  fin_cases i <;> simp [axisTwist_apply, h, hs]

/-- Where the angle is a half turn, the twist of three-space about the first axis is the half
turn about this axis: the point `(p₀, p₁, p₂)` goes to `(p₀, -p₁, -p₂)`. -/
theorem axisTwist_of_eq_pi {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : θ (p 0) = Real.pi) : axisTwist θ p = !₂[p 0, -p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [axisTwist_apply, h]

/-- The angle of a full twist of width `2 a` is a half turn at height `0`. -/
theorem twistAngle_zero {a : ℝ} (ha : 0 < a) : twistAngle a 0 = Real.pi := by
  have h : (0 + a) / (2 * a) = 1 / 2 := by
    rw [zero_add]
    field_simp
  rw [twistAngle, h, Real.smoothTransition_half]
  ring

end Surface

namespace Manifold

attribute [local instance] fact_finrank_euclideanSpace_succ

/-- The restriction to the unit sphere of the twist of three-space about the first axis with the
angle function `θ`, as a bijection of the sphere; its inverse is the twist by the opposite
angles. -/
def sphereAxisTwistEquiv (θ : ℝ → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1
    where
  toFun x := ⟨Surface.axisTwist θ x.1, by
    have h := x.2
    rw [mem_sphere_zero_iff_norm] at h ⊢
    exact (Surface.norm_axisTwist θ x.1).trans h⟩
  invFun x := ⟨Surface.axisTwist (fun t => -θ t) x.1, by
    have h := x.2
    rw [mem_sphere_zero_iff_norm] at h ⊢
    exact (Surface.norm_axisTwist _ x.1).trans h⟩
  left_inv x := Subtype.ext (Surface.axisTwist_neg_axisTwist θ x.1)
  right_inv x := Subtype.ext (Surface.axisTwist_axisTwist_neg θ x.1)

/-- The restriction to the unit sphere of the twist of three-space with a smooth angle function
is smooth. -/
theorem contMDiff_sphereAxisTwistEquiv {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereAxisTwistEquiv θ) := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => Surface.axisTwist θ x.1) :=
    (Surface.contDiff_axisTwist hθ).contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere fun x => (sphereAxisTwistEquiv θ x).2

/-- The **twist of the sphere about its polar axis** with the smooth angle function `θ`: the
diffeomorphism of the unit sphere of three-space which turns the circle of latitude at height
`t` by the angle `θ t`. -/
def sphereAxisTwist (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 where
  toEquiv := sphereAxisTwistEquiv θ
  contMDiff_toFun := contMDiff_sphereAxisTwistEquiv hθ
  contMDiff_invFun := contMDiff_sphereAxisTwistEquiv hθ.neg

/-- The twist of the sphere acts on a point as the twist of three-space does. -/
theorem sphereAxisTwist_val (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :
    (sphereAxisTwist θ hθ x).1 = Surface.axisTwist θ x.1 :=
  rfl

/-- The twist of the sphere fixes the points at whose height the angle is a multiple of a full
turn. -/
theorem sphereAxisTwist_apply_of_cos_eq_one {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1} (h : Real.cos (θ (x.1 0)) = 1) :
    sphereAxisTwist θ hθ x = x :=
  Subtype.ext (Surface.axisTwist_of_cos_eq_one h)

/-- Near a point of the sphere around whose height the angle is a multiple of a full turn, the
twist of the sphere is the identity. -/
theorem sphereAxisTwist_eventuallyEq_id {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1}
    (h : ∀ᶠ t in nhds (x.1 0), Real.cos (θ t) = 1) :
    (sphereAxisTwist θ hθ : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) =ᶠ[nhds x] id := by
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => y.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 + 1))).continuous.comp continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually h] with y hy
  exact sphereAxisTwist_apply_of_cos_eq_one hθ hy

/-- The twist of the sphere about its polar axis preserves the standard orientation of the
sphere, if around some height of the sphere the angle is a multiple of a full turn: the twist is
then the identity near a point, and the sphere is connected. -/
theorem preserves_sphereAxisTwist {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1}
    (h : ∀ᶠ t in nhds (x₀.1 0), Real.cos (θ t) = 1) :
    (sphereOrientation 2).Preserves (sphereOrientation 2) (sphereAxisTwist θ hθ) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) := connectedSpace_sphere 2
  have h₀ : (sphereOrientation 2).PreservesAt (sphereOrientation 2) (sphereAxisTwist θ hθ) x₀ :=
    ((sphereOrientation 2).preservesAt_id x₀).congr_of_eventuallyEq
      (sphereAxisTwist_eventuallyEq_id hθ h).symm
  intro x
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => (sphereAxisTwist θ hθ).isLocalDiffeomorph y) (Set.mem_univ x₀) (Set.mem_univ x)

end Manifold
