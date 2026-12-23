import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Manifold3.FibredTube

/-!
# Parametrisations of local degree one at a point

A map `ψ : ℂ × S¹ → M` into an oriented 3-manifold is positive at `a` when, read in the
coordinates `(Re z, Im z, t)` around `a`, `w = a.2 exp (i t)`, and in a chart with a positive basis
of the tangent space, it has local degree one.  For the centre of a fibred tube this is
`FibredTube.IsPositive`.

* `Manifold3.coverMap`: the coordinates around a point of `ℂ × S¹`.
* `Manifold3.IsPositiveAt`: local degree one at a point.
* `Manifold3.SeifertFibration.FibredTube.isPositive_iff_isPositiveAt`: the link with tubes.
-/

open scoped Manifold Topology
open Module Filter

namespace Manifold3

/-- The coordinates `(z, t) ↦ (a.1 + z, a.2 exp (i t))` of the solid torus around the point `a`. -/
noncomputable def coverMap (a : ℂ × Circle) (v : ℂ × ℝ) : ℂ × Circle :=
  (a.1 + v.1, a.2 * Circle.exp v.2)

/-- The coordinates start at their point. -/
theorem coverMap_zero (a : ℂ × Circle) : coverMap a 0 = a := by simp [coverMap]

/-- The coordinates are continuous. -/
theorem continuous_coverMap (a : ℂ × Circle) : Continuous (coverMap a) := by
  unfold coverMap
  fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The map `ψ` has local degree one at `a` for the orientation `o`. -/
def IsPositiveAt (o : Manifold.Orientation (𝓡 3) M) (ψ : ℂ × Circle → M) (a : ℂ × Circle) :
    Prop :=
  ∃ e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ψ a)),
    (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (ψ a) ∧
      IsOrientationPreservingAt (fun y : Fin 3 → ℝ => e.equivFun (extChartAt (𝓡 3) (ψ a)
        (ψ (coverMap a ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I, y 2))))) 0

variable {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- Positivity depends only on the map read in the coordinates around the point. -/
theorem IsPositiveAt.of_coverMap_eq {ψ ψ' : ℂ × Circle → M} {a a' : ℂ × Circle}
    (h : IsPositiveAt o ψ a) (he : ∀ x, ψ' (coverMap a' x) = ψ (coverMap a x)) :
    IsPositiveAt o ψ' a' := by
  have e0 := he 0
  rw [coverMap_zero, coverMap_zero] at e0
  unfold IsPositiveAt at h ⊢
  simp only [he]
  rw [e0]
  exact h

/-- A fibred tube is positive exactly when a map that is its parametrisation on the open solid
torus is positive at the centre of the core. -/
theorem SeifertFibration.FibredTube.isPositive_iff_isPositiveAt (V : S.FibredTube)
    {ψ : ℂ × Circle → M}
    (hψ : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ < 1 →
      ψ ((x.1 : ℂ), x.2) = V.toFun x) :
    V.IsPositive o ↔ IsPositiveAt o ψ (0, 1) := by
  have hc : ψ (0, 1) = V.centre := hψ (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1) (by simp)
  have hev : ∀ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) V.centre)) (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ y h, G y = e.equivFun (extChartAt (𝓡 3) V.centre
        (V.toFun (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) →
      G =ᶠ[𝓝 0] fun y => e.equivFun (extChartAt (𝓡 3) V.centre
        (ψ (coverMap (0, 1) ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I, y 2)))) := by
    intro e G hG
    have hc0 : Continuous fun y : Fin 3 → ℝ => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := by fun_prop
    filter_upwards [(isOpen_lt hc0.norm continuous_const).mem_nhds
      (show (0 : Fin 3 → ℝ) ∈ {y | ‖(y 0 : ℂ) + (y 1 : ℂ) * Complex.I‖ < 1} by simp)] with y hy
    have hy' : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 hy.le
    rw [hG y hy', ← hψ (⟨_, hy'⟩, _) hy]
    simp [coverMap]
  unfold FibredTube.IsPositive IsPositiveAt
  rw [hc]
  classical
  constructor
  · rintro ⟨e, G, he, hG, hG'⟩
    exact ⟨e, he, hG'.congr (hev e G hG)⟩
  · rintro ⟨e, he, hG'⟩
    refine ⟨e, fun y => if h : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) 1
      then e.equivFun (extChartAt (𝓡 3) V.centre (V.toFun (⟨_, h⟩, Circle.exp (y 2)))) else 0,
      he, fun y h => dif_pos h, hG'.congr (hev e _ fun y h => dif_pos h).symm⟩

end Manifold3
