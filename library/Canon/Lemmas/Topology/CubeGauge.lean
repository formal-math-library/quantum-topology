import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The cube as a ball

The cube `N → I` is homeomorphic to the closed unit ball of every real normed space linearly
equivalent to `N → ℝ`, by a homeomorphism carrying the boundary of the cube onto the unit sphere.

## Main results

* `Cube.exists_homeomorph_closedBall`.
-/

open Set Metric
open scoped unitInterval Topology

namespace Cube

variable {N : Type*} [Finite N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cube `N → I` is homeomorphic to the closed unit ball of a real normed space linearly
equivalent to `N → ℝ`; the boundary of the cube corresponds to the unit sphere. -/
theorem exists_homeomorph_closedBall (L : (N → ℝ) ≃L[ℝ] E) :
    ∃ h : (N → I) ≃ₜ closedBall (0 : E) 1, ∀ v, v ∈ Cube.boundary N ↔ ‖(h v : E)‖ = 1 := by
  set C : Set (N → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1 with hC
  have hint : interior C = univ.pi fun _ => Ioo (0 : ℝ) 1 := by
    rw [hC, interior_pi_set finite_univ]
    simp only [interior_Icc]
  have hCc : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (interior C).Nonempty := by
    rw [hint]
    exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨f, -, hf, hf'⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L '' C) ((convex_pi fun _ _ => convex_Icc 0 1).linear_image (L : (N → ℝ) →ₗ[ℝ] E))
    (by
      rw [show L '' C = L.toHomeomorph '' C from rfl, ← L.toHomeomorph.image_interior]
      exact hne.image _)
    (hCc.image L.continuous).isBounded
  rw [(hCc.image L.continuous).isClosed.closure_eq] at hf
  have hfr : frontier (L '' C) = L '' frontier C := (L.toHomeomorph.image_frontier C).symm
  rw [hfr] at hf'
  set g : (N → ℝ) ≃ₜ E := L.toHomeomorph.trans f with hg
  have hgC : g '' C = closedBall 0 1 := by rw [← hf, image_image]; rfl
  have hgF : g '' frontier C = sphere 0 1 := by rw [← hf', image_image]; rfl
  let e : (N → I) ≃ₜ C :=
    { toFun := fun v => ⟨fun i => v i, fun i _ => (v i).2⟩
      invFun := fun x i => ⟨(x : N → ℝ) i, x.2 i trivial⟩
      left_inv := fun v => rfl
      right_inv := fun x => rfl
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := continuous_pi fun i => Continuous.subtype_mk
        ((continuous_apply i).comp continuous_subtype_val) _ }
  refine ⟨e.trans ((g.image C).trans (Homeomorph.setCongr hgC)), fun v => ?_⟩
  change v ∈ Cube.boundary N ↔ ‖g fun i => (v i : ℝ)‖ = 1
  have hv : v ∈ Cube.boundary N ↔ (fun i => (v i : ℝ)) ∈ frontier C := by
    rw [hCc.isClosed.frontier_eq, hint, mem_sdiff]
    refine ⟨fun ⟨i, hi⟩ => ⟨fun j _ => (v j).2, fun h => ?_⟩, fun h => ?_⟩
    · rcases hi with hi | hi
      · have := (h i trivial).1
        simp [hi] at this
      · have := (h i trivial).2
        simp [hi] at this
    · have h2 := h.2
      simp only [mem_univ_pi, not_forall] at h2
      obtain ⟨i, hi⟩ := h2
      refine ⟨i, ?_⟩
      by_contra hb
      push Not at hb
      exact hi ⟨unitInterval.pos_iff_ne_zero.2 hb.1, unitInterval.lt_one_iff_ne_one.2 hb.2⟩
  rw [hv, ← mem_sphere_zero_iff_norm, ← hgF, g.injective.mem_set_image]

end Cube
