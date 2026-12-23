/-
Every connected oriented surface of finite type has a spin structure.
-/
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Surface.SpaceImmersion
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.FiniteType

/-!
# Spin structures exist on oriented surfaces of finite type

A connected oriented surface of finite type has an immersion in `ℝ³` with a transverse vector
field, and the frame of a nonzero tangent vector given by these pulls back the nontrivial class
of the frames of `ℝ³` to a spin structure.

## Main results

* `Surface.IsFiniteType.nonempty_spinStructureB`: such a surface has a spin structure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- A connected oriented surface of finite type has a spin structure, at every base vector. -/
theorem IsFiniteType.nonempty_spinStructureB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [ConnectedSpace S] (hS : IsFiniteType S) (o : Manifold.Orientation I S)
    (v₀ : Manifold.PuncturedTangentBundle I S) : Nonempty (SpinStructureB I S v₀) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨g, p, hgp⟩ := hS.2 x
  have hx : connectedComponent x = Set.univ := PreconnectedSpace.connectedComponent_eq_univ x
  have h : IsOfType S g 0 p :=
    hgp.of_homeomorph ((Homeomorph.setCongr hx).trans (Homeomorph.Set.univ _))
  obtain ⟨j, N, hj, hN, hinj, htr⟩ := h.exists_immersion_transverse o
  exact ⟨Skein.FrameSign.immersionSpin hj hN hinj htr ⟨o⟩ v₀⟩

end Surface
