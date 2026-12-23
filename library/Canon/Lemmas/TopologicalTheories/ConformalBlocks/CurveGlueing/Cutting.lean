/-
A marked surface with a circle which has a shell is a glueing up to its Lagrangian subgroup.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Lagrangian

/-!
# A marked surface cut along a circle

A marked surface in which an embedded circle with a shell misses the marked points is, with
another Lagrangian subgroup, the glueing of a marked surface whose seam is the circle.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_glueing_of_shell`: the glueing.
-/

open Set Metric Manifold
open BordismB (MarkedSurface)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- **A circle with a shell exhibits a marked surface as a glueing.**  Some marked surface has the
given one, with the induced Lagrangian subgroup, for a glueing with the circle for seam. -/
theorem exists_glueing_of_shell (S' : MarkedSurface)
    {φ : EuclideanSpace ℝ (Fin 2) → S'.surface.carrier} {R : ℝ}
    (hR : 1 < R) (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hpts : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ x ∉ S'.points) :
    ∃ (S : MarkedSurface) (p q : S.points)
      (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (L' : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S'.surface.carrier ℤ 1))
      (hL' : S'.surface.IsCupLagrangian L')
      (G : S.Glueing p q g { S' with lagrangian := L', isIntegralLagrangian := hL' }),
      range G.seam = φ '' sphere 0 1 := by
  obtain ⟨A, i, ε, c, hc⟩ := exists_isCutAlong S'.surface.orientation hR hφ hinj
  have hk := hc.continuous_pinch fun x hx => hφ ⟨x, by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
    exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩⟩
  obtain ⟨pts, ray, p, q, g, -, -, -, -, h⟩ := hc.exists_glueing S' hR hφ hinj hpts hk
  obtain ⟨L, hL⟩ := exists_isCupLagrangian A
  obtain ⟨G, -, hG⟩ := h L hL _ (hc.isCupLagrangian_induced hR hφ hinj hk hL) rfl
  exact ⟨⟨A, pts, ray, L, hL⟩, p, q, g, _, _, G, hG⟩

end FarTopology.ConformalBlocks.CurveGlueing

end
