import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Manifold.Topological
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Canon.Lemmas.Port.Notions.Manifold.EulerCharacteristic
import Canon.Lemmas.Port.Knot.Tube.BoundarySlopeTransport
import Canon.Lemmas.Port.Manifold.Curve.Class
import Canon.Lemmas.Port.Manifold.EulerCharacteristic
import Canon.Lemmas.Port.Manifold.OrientedHomeomorphTrans
import Canon.Lemmas.Port.Manifold.Slope

/-!
# Surfaces in the exterior of a mirror image

The reflection of the three-sphere carries a Seifert-framed tube about a knot, with its discs
reflected, to one about the mirror image, so that an essential surface of slope `r` and ratio `x`
gives one of slope `-r` and the same ratio.
-/

noncomputable section

open Set Metric Topology Filter

namespace Port

open SphereThree Link

/-- The reflection of the three-sphere in its third coordinate. -/
def sphereFlip : SphereThree ≃ₜ SphereThree where
  toFun q := mk' !₂[q.1 0, q.1 1, -q.1 2, q.1 3] (by simpa using sq_sum_eq_one q)
  invFun q := mk' !₂[q.1 0, q.1 1, -q.1 2, q.1 3] (by simpa using sq_sum_eq_one q)
  left_inv q := Subtype.ext <| by ext i; fin_cases i <;> simp [mk']
  right_inv q := Subtype.ext <| by ext i; fin_cases i <;> simp [mk']
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

theorem ofSphereThree_sphereFlip (q : SphereThree) :
    ofSphereThree (sphereFlip q) = zReflection (ofSphereThree q) := by
  ext i
  fin_cases i <;> simp [sphereFlip, ofSphereThree, mk', zReflection, neg_div]

theorem sphereFlip_eq_northPole_iff (q : SphereThree) :
    sphereFlip q = northPole ↔ q = northPole := by
  rw [eq_northPole_iff, eq_northPole_iff]
  simp [sphereFlip, mk']

/-- The reflection in the horizontal plane as linear coordinates. -/
def zReflectionEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := zReflection
      map_add' := fun u v => by ext i; fin_cases i <;> simp [zReflection, add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [zReflection]
      invFun := zReflection
      left_inv := zReflection_zReflection
      right_inv := zReflection_zReflection }

/-- The reflection of the disc factor of `S¹ × ℂ`. -/
def discFlip : Circle × ℂ ≃ₜ Circle × ℂ :=
  (Homeomorph.refl Circle).prodCongr Complex.conjCLE.toHomeomorph

/-- A tube with the sphere and its disc factor reflected. -/
def mirrorTube (τ : SolidTorus → SphereThree) (p : SolidTorus) : SphereThree :=
  sphereFlip (τ (p.1, ⟨starRingEnd ℂ (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact mem_closedBall_zero_iff.1 p.2.2⟩))

/-- The reversal of the meridian factor of the torus. -/
def meridianFlip : Torus ≃ₜ Torus :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)

end Port

end
