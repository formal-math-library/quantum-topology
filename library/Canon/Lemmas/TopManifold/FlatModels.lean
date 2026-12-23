/-
The standard plane in `ℝ⁴`: the flat disc and its boundary circle.
-/
import Canon.Lemmas.TopManifold.SphereChart
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The flat disc and the standard circle in `ℝ⁴`

The plane `x₂ = x₃ = 0` of `ℝ⁴` is identified with `ℝ²` by an explicit linear isometry.  It cuts
the closed unit ball in a disc and the unit sphere in a great circle, and the identification
restricts to homeomorphisms with the closed unit disc and the unit circle of `ℝ²`.  The last
section identifies the unit circle and the closed unit disc of `ℂ` with those of `ℝ²`.  Nothing
here refers to the notions of `Canon/TopManifold`.
-/

open Metric Set

namespace TopManifold

/-- The inclusion `ℝ² → ℝ⁴`, `(a, b) ↦ (a, b, 0, 0)`. -/
noncomputable def planeIncl (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1, 0, 0]

/-- The projection `ℝ⁴ → ℝ²`, `(a, b, c, d) ↦ (a, b)`. -/
noncomputable def planeProj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, x 1]

/-- The inclusion of the plane is continuous. -/
theorem continuous_planeIncl : Continuous planeIncl := by
  unfold planeIncl
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The projection to the plane is continuous. -/
theorem continuous_planeProj : Continuous planeProj := by
  unfold planeProj
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The projection undoes the inclusion. -/
theorem planeProj_planeIncl (p : EuclideanSpace ℝ (Fin 2)) : planeProj (planeIncl p) = p := by
  ext j
  fin_cases j <;> simp [planeProj, planeIncl]

/-- On the plane `x₂ = x₃ = 0` the inclusion undoes the projection. -/
theorem planeIncl_planeProj {x : EuclideanSpace ℝ (Fin 4)} (h2 : x 2 = 0) (h3 : x 3 = 0) :
    planeIncl (planeProj x) = x := by
  ext j
  fin_cases j <;> simp [planeProj, planeIncl, h2, h3]

/-- The inclusion of the plane takes its values in the plane `x₂ = x₃ = 0`. -/
theorem planeIncl_two (p : EuclideanSpace ℝ (Fin 2)) : planeIncl p 2 = 0 := by
  simp [planeIncl]

/-- The inclusion of the plane takes its values in the plane `x₂ = x₃ = 0`. -/
theorem planeIncl_three (p : EuclideanSpace ℝ (Fin 2)) : planeIncl p 3 = 0 := by
  simp [planeIncl]

/-- The projection to the plane keeps the coordinate of index `0`. -/
theorem planeProj_zero (x : EuclideanSpace ℝ (Fin 4)) : planeProj x 0 = x 0 := by
  simp [planeProj]

/-- The inclusion of the plane preserves norms. -/
theorem norm_planeIncl (p : EuclideanSpace ℝ (Fin 2)) : ‖planeIncl p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [planeIncl, Fin.sum_univ_four, Fin.sum_univ_two]

/-- On the plane `x₂ = x₃ = 0` the projection preserves norms. -/
theorem norm_planeProj {x : EuclideanSpace ℝ (Fin 4)} (h2 : x 2 = 0) (h3 : x 3 = 0) :
    ‖planeProj x‖ = ‖x‖ := by
  rw [← norm_planeIncl, planeIncl_planeProj h2 h3]

/-- The closed unit disc of `ℝ²` is homeomorphic to the flat disc `x₂ = x₃ = 0` of the closed
unit ball of `ℝ⁴`, by `(a, b) ↦ (a, b, 0, 0)`. -/
noncomputable def flatDiscHomeomorph :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} where
  toFun p := ⟨⟨planeIncl p, by
    rw [mem_closedBall_zero_iff, norm_planeIncl]
    exact mem_closedBall_zero_iff.1 p.2⟩, planeIncl_two _, planeIncl_three _⟩
  invFun x := ⟨planeProj x.1, by
    rw [mem_closedBall_zero_iff, norm_planeProj x.2.1 x.2.2]
    exact mem_closedBall_zero_iff.1 x.1.2⟩
  left_inv p := Subtype.ext (planeProj_planeIncl _)
  right_inv x := Subtype.ext (Subtype.ext (planeIncl_planeProj x.2.1 x.2.2))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_planeIncl.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_planeProj.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- `flatDiscHomeomorph` is `(a, b) ↦ (a, b, 0, 0)`. -/
theorem flatDiscHomeomorph_apply (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((flatDiscHomeomorph p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = planeIncl p :=
  rfl

/-- `flatDiscHomeomorph` preserves norms. -/
theorem norm_flatDiscHomeomorph (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖((flatDiscHomeomorph p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ :=
  norm_planeIncl _

/-- The great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴` is homeomorphic to the unit circle
of `ℝ²`, by `(a, b, 0, 0) ↦ (a, b)`. -/
noncomputable def greatCircleHomeomorph :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun x := ⟨planeProj x.1, by
    rw [mem_sphere_zero_iff_norm, norm_planeProj x.2.1 x.2.2]
    exact mem_sphere_zero_iff_norm.1 x.1.2⟩
  invFun p := ⟨⟨planeIncl p, by
    rw [mem_sphere_zero_iff_norm, norm_planeIncl]
    exact mem_sphere_zero_iff_norm.1 p.2⟩, planeIncl_two _, planeIncl_three _⟩
  left_inv x := Subtype.ext (Subtype.ext (planeIncl_planeProj x.2.1 x.2.2))
  right_inv p := Subtype.ext (planeProj_planeIncl _)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_planeProj.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_planeIncl.comp continuous_subtype_val

end TopManifold

/-! ### Complex and Euclidean models of the circle and the disc

The isometry of `ℂ` with `ℝ²` given by real and imaginary part identifies the unit circle
`Circle` with the unit sphere of `EuclideanSpace ℝ (Fin 2)`, and the closed unit discs of the
two planes. -/

/-- The unit circle of the complex plane is the unit circle of the Euclidean plane. -/
noncomputable def Circle.homeomorphEuclideanSphere :
    Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype
    (p := fun z => z ∈ Submonoid.unitSphere ℂ)
    (q := fun y => y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun z => by
      simp [Submonoid.unitSphere])

/-- The closed unit disc of the complex plane is the closed unit disc of the Euclidean plane. -/
noncomputable def Complex.closedBallHomeomorphEuclidean :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype
    (p := fun z => z ∈ closedBall (0 : ℂ) 1)
    (q := fun y => y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun z => by
      simp)

/-- The identification of the two closed unit discs preserves the norm; in particular it carries
the unit circle onto the unit circle. -/
theorem Complex.norm_closedBallHomeomorphEuclidean (z : closedBall (0 : ℂ) 1) :
    ‖(Complex.closedBallHomeomorphEuclidean z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ := by
  show ‖Complex.orthonormalBasisOneI.repr (z : ℂ)‖ = _
  simp
