import Canon.Lemmas.Manifold.TorusFrame

/-!
# The angle coordinate of the circle

Near the point `proj 0` of the circle `ℝ / ℤ = FlatTorus 1` the preferred chart gives a real
coordinate, the angle, which recovers `θ` from the class of a small `θ` and whose differential
is the coordinate of a tangent vector: the preferred charts of the flat torus are local inverses
of the covering projection.

## Main results

* `Manifold.FlatTorus.eventually_angleCoord_proj`: the angle of the class of a small `θ` is `θ`.
* `Manifold.FlatTorus.mdifferentiableAt_angleCoord`, `Manifold.FlatTorus.mfderiv_angleCoord`: on the domain
  of the chart the angle is differentiable and its differential is `u ↦ u 0`.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

/-- The angle coordinate of the circle `ℝ / ℤ` near the point `proj 0`: the coordinate of the
preferred chart at that point, shifted so that it vanishes there. Outside the domain of that
chart the value is not meaningful. -/
def angleCoord (y : FlatTorus 1) : ℝ :=
  (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1))) y) 0 -
    (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))
      (proj (0 : EuclideanSpace ℝ (Fin 1)))) 0

/-- Near `0` the angle coordinate of the class of `θ` is `θ`. -/
theorem eventually_angleCoord_proj :
    ∀ᶠ θ in 𝓝 (0 : ℝ), angleCoord (proj (EuclideanSpace.single 0 θ)) = θ := by
  have h0 : (EuclideanSpace.single (0 : Fin 1) (0 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := by
    simp
  have hc : ContinuousAt (fun θ : ℝ => (EuclideanSpace.single (0 : Fin 1) θ :
      EuclideanSpace ℝ (Fin 1))) 0 := by
    have e : (fun θ : ℝ => (EuclideanSpace.single (0 : Fin 1) θ : EuclideanSpace ℝ (Fin 1))) =
        fun θ => θ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext θ
      ext i
      rw [Subsingleton.elim i 0]
      simp
    rw [e]
    fun_prop
  have h : ∀ᶠ w in 𝓝 (EuclideanSpace.single (0 : Fin 1) (0 : ℝ) : EuclideanSpace ℝ (Fin 1)),
      extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1))) (proj w) =
        w + (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))
          (proj (0 : EuclideanSpace ℝ (Fin 1))) - 0) := by
    rw [h0]
    exact eventually_extChartAt_proj (proj (0 : EuclideanSpace ℝ (Fin 1)))
      (w₀ := (0 : EuclideanSpace ℝ (Fin 1))) (mem_extChartAt_source _)
  filter_upwards [hc.eventually h] with θ hθ
  unfold angleCoord
  rw [hθ]
  simp

/-- Above the domain of the chart at `proj 0` the angle coordinate, pulled back to the line, has
the coordinate functional as its derivative. -/
theorem hasFDerivAt_angleCoord_comp_proj {x : EuclideanSpace ℝ (Fin 1)}
    (hx : proj x ∈ (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).source) :
    HasFDerivAt (angleCoord ∘ proj) (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      x := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) =>
      EuclideanSpace.proj (0 : Fin 1) w +
        (((extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1))) (proj x)) 0 - x 0) -
          (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))
            (proj (0 : EuclideanSpace ℝ (Fin 1)))) 0))
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.add_const _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_extChartAt_proj (proj (0 : EuclideanSpace ℝ (Fin 1))) hx] with w hw
  have e : (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) w = w 0 := rfl
  simp only [Function.comp_apply, angleCoord, hw, e, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- The angle coordinate is differentiable on the domain of the chart at `proj 0`. -/
theorem mdifferentiableAt_angleCoord {y : FlatTorus 1}
    (hy : y ∈ (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).source) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) angleCoord y := by
  have hp := proj_extChartAt (proj (0 : EuclideanSpace ℝ (Fin 1))) hy
  rw [← hp]
  exact (mdifferentiableAt_proj_iff angleCoord _).2
    (hasFDerivAt_angleCoord_comp_proj (by rw [hp]; exact hy)).differentiableAt

/-- On the domain of the chart at `proj 0` the differential of the angle coordinate is the
coordinate of the tangent vector. -/
theorem mfderiv_angleCoord {y : FlatTorus 1}
    (hy : y ∈ (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).source)
    (u : EuclideanSpace ℝ (Fin 1)) : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) angleCoord y u = u 0 := by
  have hp := proj_extChartAt (proj (0 : EuclideanSpace ℝ (Fin 1))) hy
  have key : ∀ (z : FlatTorus 1) (_ : z = y) (x : EuclideanSpace ℝ (Fin 1)) (_ : proj x = z)
      (u : EuclideanSpace ℝ (Fin 1)), mfderiv (𝓡 1) 𝓘(ℝ, ℝ) angleCoord z u = u 0 := by
    rintro z rfl x rfl u
    rw [mfderiv_proj_eq_fderiv, (hasFDerivAt_angleCoord_comp_proj hy).fderiv]
    rfl
  exact key y rfl _ hp u

end Manifold.FlatTorus
