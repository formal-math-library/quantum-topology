import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation
import Canon.Other.Proofs.Lemmas.Manifold.Planar.Equation
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# Meridians of the drawn circle in the three-sphere

The equation of the circle extends to a continuous function on the sphere that vanishes exactly on
the circle; every meridian of the circle winds once round the origin under it.

## Main results

* `Canon.RibbonGraphExamples.hasLogShift_sphereEquation`
-/

noncomputable section

open Set Filter Canon.SlicedTangle
open scoped Topology Real Manifold ContDiff

namespace Canon.RibbonGraphExamples

/-- The circle in the sphere, with its parameter. -/
def sphereCircle (t : ℝ) : SphereThree := toSphereThree (circleCurve t)

/-- The equation of the circle on the sphere. -/
def sphereEquation : SphereThree → ℂ := sphereMap circleEquation

theorem sphereEquation_eq_zero_iff (q : SphereThree) :
    sphereEquation q = 0 ↔ q ∈ range sphereCircle := by
  have h : {x | circleEquation x = 0 ∧ x 1 = 0} = range circleCurve :=
    Set.ext circleEquation_eq_zero_iff
  rw [sphereEquation, sphereMap_eq_zero_iff, h, ← range_comp]
  rfl

lemma circleEquation_lower (x : EuclideanSpace ℝ (Fin 3)) :
    x 1 ^ 2 - 5 / 4 ≤ circleEquation x ∧ ‖x‖ ^ 2 / 2 - 10 ≤ circleEquation x := by
  have hw : halfWidthSq (x 2) ≤ 1 / 4 + (1 - 16 * (x 2 - 1) ^ 2) ∧
      halfWidthSq (x 2) ≤ 1 / 4 := by
    refine ⟨?_, offsetSq_le _⟩
    rcases le_or_gt (1 - 16 * (x 2 - 1) ^ 2) 0 with h | h
    · simp [halfWidthSq, offsetSq, h]
    · linarith [show halfWidthSq (x 2) ≤ 1 / 4 from offsetSq_le _]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, circleEquation]
  constructor
  · nlinarith [sq_nonneg (x 0 - 3 / 2)]
  · nlinarith [sq_nonneg (x 0 - 3), sq_nonneg (x 2 - 2), sq_nonneg (x 2 - 1), sq_nonneg (x 1)]

theorem continuous_sphereEquation : Continuous sphereEquation := by
  refine continuous_sphereMap continuous_circleEquation (fun x => (circleEquation_lower x).1) ?_
  refine tendsto_atTop_mono (fun x => (circleEquation_lower x).2) ?_
  exact tendsto_atTop_add_const_right _ _
    (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_div_const
      (by norm_num))

/-- A meridian of the circle in the sphere winds once round the origin under the equation. -/
theorem hasLogShift_sphereEquation {K : Set SphereThree} (hK : K = range sphereCircle)
    {γ : C(Circle, ↥Kᶜ)}
    (h : IsMeridianLoop (ManifoldOrientation.sphere 3) K sphereCircle univ γ) :
    HasLogShift (fun t => sphereEquation (γ (Circle.exp (2 * π * t)))) 1 := by
  obtain ⟨φ, hloc, -, hor, hmem, ⟨s, hs, hsc, hsa⟩, hγ⟩ := h
  have hflat : ∀ u, circleCurve u 1 = 0 ∧ circleEquation (circleCurve u) = 0 := fun u =>
    ⟨by simp [circleCurve], circleEquation_circleCurve u⟩
  have hL := hasLogShift_sphereMap hloc hor continuous_sphereEquation hs hsc
    (fun z => (hsa z).2) (fun x hx => (hmem x).1 (hK ▸ (sphereEquation_eq_zero_iff _).1 hx)) 0
    (hasFDerivAt_circleEquation (hflat (s 0)).1) (by simp [circleDifferential])
    (contDiff_circleCurve.differentiable (by simp) (s 0)).hasDerivAt (Eventually.of_forall hflat)
    (circleDifferential_planeFraming_pos (s 0))
  convert hL using 2 with t
  rw [hγ]
  show sphereEquation (φ !₂[_, _, 0]) = sphereEquation (φ (horizontalCircle t))
  rw [horizontalCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

end Canon.RibbonGraphExamples

end
