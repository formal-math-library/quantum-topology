/-
Invariance of domain for manifolds with boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Injective images in manifolds with boundary

A map between manifolds of the same dimension that is continuous and injective on an open set of
interior points sends this set onto an open set of interior points.

## Main results

* `Manifold.isOpen_image_and_isInteriorPoint`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E E' H H' X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M] [ChartedSpace H' M]

/-- **Invariance of domain** for manifolds with boundary of the same dimension: a map that is
continuous and injective on an open set of interior points has an open image of interior
points. -/
theorem isOpen_image_and_isInteriorPoint (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    {U : Set X} (hU : IsOpen U) (hUi : ∀ x ∈ U, I.IsInteriorPoint x) {f : X → M}
    (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) ∧ ∀ x ∈ U, I'.IsInteriorPoint (f x) := by
  have key : ∀ x ∈ U, f '' U ∈ 𝓝 (f x) ∧ I'.IsInteriorPoint (f x) := fun x hx => by
    set φ := extChartAt I x
    set ψ := extChartAt I' (f x)
    have hA : IsOpen (U ∩ f ⁻¹' ψ.source) :=
      hf.isOpen_inter_preimage hU (isOpen_extChartAt_source (f x))
    let V : Set E := interior (φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' ψ.source))
    have hVs : V ⊆ φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' ψ.source) := interior_subset
    have hxV : φ x ∈ V := by
      refine mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)
      · exact mem_interior_iff_mem_nhds.1 ((I.isInteriorPoint_iff (x := x)).1 (hUi x hx))
      · refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
        rw [extChartAt_to_inv]
        exact hA.mem_nhds ⟨hx, mem_extChartAt_source _⟩
    let g : E → E' := fun z => ψ (f (φ.symm z))
    have hgx : g (φ x) = ψ (f x) := by simp only [g, φ, extChartAt_to_inv]
    have hopen : IsOpen (g '' V) := Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim isOpen_interior
      ((continuousOn_extChartAt (f x)).comp (hf.comp ((continuousOn_extChartAt_symm x).mono
        fun z hz => (hVs hz).1) fun z hz => (hVs hz).2.1) fun z hz => (hVs hz).2.2)
      fun a ha b hb h => φ.symm.injOn (hVs ha).1 (hVs hb).1
        (hi (hVs ha).2.1 (hVs hb).2.1 (ψ.injOn (hVs ha).2.2 (hVs hb).2.2 h))
    have hmem : ψ (f x) ∈ g '' V := hgx ▸ mem_image_of_mem g hxV
    refine ⟨?_, interior_maximal ?_ hopen hmem⟩
    · filter_upwards [(continuousAt_extChartAt (f x)).preimage_mem_nhds (hopen.mem_nhds hmem),
        extChartAt_source_mem_nhds (I := I') (f x)] with y hy hys
      obtain ⟨v, hv, hvy⟩ := hy
      exact ⟨φ.symm v, (hVs hv).2.1, ψ.injOn (hVs hv).2.2 hys hvy⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact extChartAt_target_subset_range (f x) (ψ.map_source (hVs hz).2.2)
  exact ⟨isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, hx, rfl⟩; exact (key x hx).1),
    fun x hx => (key x hx).2⟩

end Manifold
