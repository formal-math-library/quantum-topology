/-
The radial homeomorphism from the square to the disc of the complex plane.
-/
import Canon.Lemmas.Topology.CubeBall
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The square and the disc

The radial map from the plane with the sup norm to the complex plane carries the square of radius
`r` onto the disc of radius `r`.

* `Canon.CubeBall.cubeToDisc`: the homeomorphism, with `Canon.CubeBall.norm_cubeToDisc`.
-/

open WithLp Metric

namespace Canon.CubeBall

/-- The radial homeomorphism from the plane with the sup norm to the complex plane. -/
noncomputable def cubeToDisc : (Fin 2 → ℝ) ≃ₜ ℂ where
  toFun v := Complex.equivRealProd.symm (cubeToBall v 0, cubeToBall v 1)
  invFun z := ballToCube ![z.re, z.im]
  left_inv v := by
    conv_rhs => rw [← ballToCube_cubeToBall v]
    exact congrArg ballToCube (funext fun i => by fin_cases i <;> simp)
  right_inv z := by
    simp only [cubeToBall_ballToCube]
    exact Complex.ext (by simp) (by simp)
  continuous_toFun := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply 0).comp continuous_cubeToBall).prodMk
        ((continuous_apply 1).comp continuous_cubeToBall))
  continuous_invFun := continuous_ballToCube.comp (continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im)

/-- The radial homeomorphism preserves the norm. -/
theorem norm_cubeToDisc (v : Fin 2 → ℝ) : ‖cubeToDisc v‖ = ‖v‖ := by
  rw [← norm_toLp_cubeToBall v, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp [cubeToDisc]

/-- The closed square goes onto the closed disc. -/
theorem image_cubeToDisc_closedBall :
    cubeToDisc '' closedBall (0 : Fin 2 → ℝ) 1 = closedBall 0 1 := by
  ext z
  rw [cubeToDisc.image_eq_preimage_symm, Set.mem_preimage, mem_closedBall_zero_iff,
    mem_closedBall_zero_iff, ← norm_cubeToDisc (cubeToDisc.symm z), cubeToDisc.apply_symm_apply]

/-- The open square goes onto the open disc. -/
theorem image_cubeToDisc_ball : cubeToDisc '' ball (0 : Fin 2 → ℝ) 1 = ball 0 1 := by
  ext z
  rw [cubeToDisc.image_eq_preimage_symm, Set.mem_preimage, mem_ball_zero_iff,
    mem_ball_zero_iff, ← norm_cubeToDisc (cubeToDisc.symm z), cubeToDisc.apply_symm_apply]

/-- The boundary of the square goes onto the circle. -/
theorem image_cubeToDisc_sphere : cubeToDisc '' sphere (0 : Fin 2 → ℝ) 1 = sphere 0 1 := by
  ext z
  rw [cubeToDisc.image_eq_preimage_symm, Set.mem_preimage, mem_sphere_zero_iff_norm,
    mem_sphere_zero_iff_norm, ← norm_cubeToDisc (cubeToDisc.symm z), cubeToDisc.apply_symm_apply]

end Canon.CubeBall
