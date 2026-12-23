/-
The class of the disc bounded by a cylinder brane.
-/
import Canon.Lemmas.SkeinCount.CylinderBrane
import Canon.Lemmas.SkeinCount.DiscClass

/-!
# The disc of a cylinder

The disc `z ↦ (z, 0, 0)` with boundary on the cylinder of radius one, its class at each time of the
constant family, and the winding of its boundary.
-/

noncomputable section

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Cylinder

open JHolomorphic SkeinCount

/-- The disc at time `s`. -/
def flatDisc (s : ℝ) (z : ℂ) : (Fin 3 → ℂ) × ℝ := (![z, 0, 0], s)

theorem continuous_flatDisc (s : ℝ) : Continuous (flatDisc s) := by
  refine (continuous_pi fun k => ?_).prodMk continuous_const
  fin_cases k <;> simp <;> fun_prop

theorem mapsTo_flatDisc (s : ℝ) : MapsTo (flatDisc s) (sphere 0 1) (track standing.map) := by
  intro z hz
  exact (range_cylinderMap one_pos).symm.subset
    ⟨mem_sphere_zero_iff_norm.1 hz, rfl, rfl⟩

/-- The class of the disc at time `s`. -/
def flatDiscClass (s : ℝ) : standing.RelativeClass :=
  discClass (track standing.map) (flatDisc s)

theorem flatDiscClass_eq (s t : ℝ) : flatDiscClass s = flatDiscClass t := by
  refine Disc.discClass_eq_of_homotopy (fun a z => flatDisc ((1 - a) * s + a * t) z) ?_ ?_ ?_ ?_
  · refine Continuous.continuousOn (Continuous.prodMk (continuous_pi fun k => ?_) (by fun_prop))
    fin_cases k <;> simp <;> fun_prop
  · intro z _; simp
  · intro z _; simp
  · intro a _ z hz
    exact mapsTo_flatDisc _ hz

/-- Pushing the boundary of a disc class forward commutes with taking the boundary. -/
theorem boundary_discClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {L : Set Y}
    {L' : Set Z} (f : C(Y, Z)) (hf : MapsTo f L L') (u : ℂ → Y) (hu : Continuous u)
    (huL : MapsTo u (sphere 0 1) L) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (restrictPair f hf)) 1).hom
        ((relativeHomology.boundary ℤ univ L (subset_univ _) 1).hom (discClass L u)) =
      (relativeHomology.boundary ℤ univ L' (subset_univ _) 1).hom (discClass L' (f ∘ u)) := by
  rw [← map_discClass f hf hu.continuousOn huL]
  exact congrArg (fun g => g.hom (discClass L u))
    (relativeHomology.boundary_naturality (R := ℤ) f (subset_univ _) (subset_univ _)
      (mapsTo_univ (⇑f) univ) hf 1)

/-- The boundary of the disc winds once. -/
theorem exists_boundaryClass_flatDiscClass :
    ∃ h : standing.BoundaryGroup →ₗ[ℤ] ℤ,
      ∀ s, h (standing.boundaryClass (flatDiscClass s)) = 1 := by
  obtain ⟨φ, hφ⟩ := PuncturedPlane.exists_hom _ bijective_zsmul_discClass
  refine ⟨pullClass φ, fun s => (congrArg φ ?_).trans hφ⟩
  exact boundary_discClass firstCoord (mapsTo_firstCoord (fun _ => 1) fun _ => one_pos)
    (flatDisc s) (continuous_flatDisc s) (mapsTo_flatDisc s)

end SkeinsOnBranes.Cylinder
