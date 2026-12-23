/-
The direction of the boundary line of the closed half-plane.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.UTurnStates

/-!
# The boundary line of the half-plane is totally ordered

The boundary of the closed half-plane `x₀ ≥ 0`, with its standard orientation, is the line
`x₀ = 0`, and it runs in the direction of decreasing `x₁`: the point `v` comes before the point
`w` exactly when the second coordinate of `w` is the smaller one.  So the smooth function `-x₁`
increases along the boundary and is injective on it, and any two different boundary points are
comparable.

## Main results

* `Skein.HalfPlaneBoundary.val_one_lt_of_boundaryPrecedes`: if `v` comes before `w` on the
  boundary of the half-plane, then the second coordinate of `w` is the smaller one.
* `Skein.HalfPlaneBoundary.boundaryPrecedes_or_of_ne`,
  `Skein.HalfPlaneBoundary.boundaryPrecedes_or_of_mem_boundary`: of two different boundary points
  one comes before the other.
* `Skein.HalfPlaneBoundary.contMDiff_neg_val_one`, `Skein.HalfPlaneBoundary.eq_of_neg_val_one_eq`:
  the function `-x₁` is smooth and injective on the boundary.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfPlaneBoundary

/-- The function `(a, b) ↦ -b` on the closed half-plane is smooth. -/
theorem contMDiff_neg_val_one :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun z : EuclideanHalfSpace 2 => -z.val 1) := by
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : EuclideanHalfSpace 2 => z.val) := (𝓡∂ 2).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      (fun v : EuclideanSpace ℝ (Fin 2) => -v 1) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  exact h2.comp h1

/-- If the point `v` comes before the point `w` on the boundary of the half-plane with its
standard orientation, then the second coordinate of `w` is smaller than that of `v`. -/
theorem val_one_lt_of_boundaryPrecedes {v w : EuclideanHalfSpace 2}
    (h : BoundaryPrecedes halfPlaneOrientation v w) : w.1 1 < v.1 1 := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, hyx, rfl, rfl⟩ := h
  exact snd_lt_snd_of_isOrientedHalfDisc hψ hx hy hyx

/-- Of two different boundary points of the half-plane one comes before the other. -/
theorem boundaryPrecedes_or_of_ne {v w : EuclideanHalfSpace 2}
    (hv : v ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hw : w ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (hne : v ≠ w) :
    BoundaryPrecedes halfPlaneOrientation v w ∨ BoundaryPrecedes halfPlaneOrientation w v := by
  rw [Surface.HalfSpace.mem_boundary_iff] at hv hw
  have ev := eq_bpt hv
  have ew := eq_bpt hw
  rcases lt_trichotomy (v.1 1) (w.1 1) with h | h | h
  · right
    rw [ev, ew]
    exact boundaryPrecedes_bpt h
  · exact absurd (ev.trans ((congrArg bpt h).trans ew.symm)) hne
  · left
    rw [ev, ew]
    exact boundaryPrecedes_bpt h

/-- Any two different points of the boundary of the half-plane are comparable in the direction
of the boundary: the form in which the general statements on the class of a stated diagram take
this fact. -/
theorem boundaryPrecedes_or_of_mem_boundary :
    ∀ v ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
      ∀ w ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), v ≠ w →
        connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) v =
          connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) w →
        BoundaryPrecedes halfPlaneOrientation v w ∨ BoundaryPrecedes halfPlaneOrientation w v :=
  fun _ hv _ hw hne _ => boundaryPrecedes_or_of_ne hv hw hne

/-- A boundary point of the half-plane is determined by its second coordinate. -/
theorem eq_of_neg_val_one_eq {v w : EuclideanHalfSpace 2}
    (hv : v ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hw : w ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h : -v.1 1 = -w.1 1) : v = w := by
  rw [Surface.HalfSpace.mem_boundary_iff] at hv hw
  rw [eq_bpt hv, eq_bpt hw, neg_inj.1 h]

end Skein.HalfPlaneBoundary
