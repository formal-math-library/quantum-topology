/-
The boundary of the solid torus is a torus.
-/
import Canon.Manifold3.Models.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The boundary of the solid torus

The boundary of the solid torus `S¹ × D²`, a 3-manifold with boundary over the half-space, is
homeomorphic to the torus `S¹ × S¹`, and it is connected.

## Main results

* `Manifold3.SolidTorus.boundaryTorus`: the torus `S¹ × S¹` as the boundary of the solid torus.
* `Manifold3.SolidTorus.isEmbedding_boundaryTorus`, `Manifold3.SolidTorus.range_boundaryTorus`:
  it is an embedding onto the boundary.
* `Manifold3.SolidTorus.nonempty_homeomorph_boundary`,
  `Manifold3.SolidTorus.isConnected_boundary`.
-/

open Set Topology Metric
open scoped Manifold

namespace Manifold3

namespace SolidTorus

/-- The map `(a, b) ↦ (a, b)` from the torus `S¹ × S¹` to the solid torus, read in the model
`D² × S¹`: the first circle is the boundary circle of the disc. -/
noncomputable def boundaryTorus : C(Circle × Circle, SolidTorus) :=
  ⟨fun p => toComplexModel.symm
      (⟨(p.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, p.2),
    toComplexModel.symm.continuous.comp
      ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
        continuous_snd)⟩

theorem isEmbedding_boundaryTorus : IsEmbedding boundaryTorus := by
  have h1 : IsEmbedding fun a : Circle =>
      (⟨(a : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ : closedBall (0 : ℂ) 1) :=
    IsEmbedding.subtypeVal.codRestrict _ _
  exact toComplexModel.symm.isEmbedding.comp (h1.prodMap IsEmbedding.id)

/-- The image of the torus is the boundary of the solid torus. -/
theorem range_boundaryTorus : range boundaryTorus = (𝓡∂ 3).boundary SolidTorus := by
  rw [boundary_eq]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change ‖(disc (toComplexModel.symm _)).val‖ = 1
    rw [← norm_toComplexModel_fst, Homeomorph.apply_symm_apply]
    exact Circle.norm_coe _
  · intro hp
    have hp' : ‖(disc p).val‖ = 1 := hp
    rw [← norm_toComplexModel_fst] at hp'
    refine ⟨(⟨((toComplexModel p).1 : ℂ), mem_sphere_zero_iff_norm.2 hp'⟩, (toComplexModel p).2),
      ?_⟩
    exact toComplexModel.symm_apply_apply p

/-- The boundary of the solid torus is a torus. -/
theorem nonempty_homeomorph_boundary :
    Nonempty ((𝓡∂ 3).boundary SolidTorus ≃ₜ Circle × Circle) :=
  ⟨(Homeomorph.setCongr range_boundaryTorus.symm).trans isEmbedding_boundaryTorus.toHomeomorph.symm⟩

/-- The boundary of the solid torus is connected. -/
theorem isConnected_boundary : IsConnected ((𝓡∂ 3).boundary SolidTorus) := by
  rw [← range_boundaryTorus]
  exact isConnected_range boundaryTorus.continuous

end SolidTorus

end Manifold3
