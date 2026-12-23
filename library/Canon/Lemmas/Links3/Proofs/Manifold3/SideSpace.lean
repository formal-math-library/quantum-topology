import Canon.Bridge.Proofs.Manifold3.TubularExists
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Unique

/-!
# A 3-manifold cut open along a surface

Some proofs cut a compact 3-manifold `M` open along a surface `S` by taking the space of sides
`Manifold3.SideSpace S` with its projection `Manifold3.SideSpace.proj` to `M`. There the surface is
the zero set of the last coordinate of a chart around every point of `M`. We show that this space is
the manifold cut along `S` in the official sense, `Manifold3.IsCutAlongSurface`, and that every
manifold cut along `S` in that sense is homeomorphic to it over `M`.

## Main results

* `Published3.Links.isCutAlongSurface_proj`: the space of sides is the manifold cut along `S`.
* `Published3.Links.isCutAlongSurface_iff`: a map exhibits a space as `M` cut along `S` exactly when
  the space is homeomorphic over `M` to the space of sides.
-/

open Manifold3 Manifold3.SideSpace Set

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {S : Set M}
  (hS : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source)

include hS

/-- **The space of sides is the manifold cut open.** Let every point of a compact Hausdorff space
`M` have a chart to the half-space of dimension 3 in which `S` is the zero set of the last
coordinate. Then the projection of the space of sides exhibits it as `M` cut along `S`. -/
theorem isCutAlongSurface_proj : IsCutAlongSurface S (proj : SideSpace S → M) := by
  refine ⟨compactSpace hS, isTopologicalManifold hS, continuous_proj, surjective_proj hS,
    fun F hF G _ h => eq_of_proj_eq_of_notMem h hF,
    fun F hF => (mem_boundary_iff hS F).2 (.inl hF), fun y hy => ?_, fun F => ?_⟩
  · obtain ⟨F, rfl⟩ := surjective_proj hS y
    obtain ⟨G, ⟨hG, hne⟩, hu⟩ := existsUnique_other hS ⟨F, hy⟩
    refine ncard_eq_two.2 ⟨F, G.1, fun h => hne (Subtype.ext h.symm), ?_⟩
    ext H
    refine ⟨fun hH => or_iff_not_imp_left.2 fun hHF => ?_, ?_⟩
    · have hHF' : proj H = proj F := hH
      exact congrArg Subtype.val (hu ⟨H, (congrArg (· ∈ S) hHF').mpr hy⟩
        ⟨hHF', fun h => hHF (congrArg Subtype.val h)⟩)
    · rintro (rfl | rfl)
      exacts [rfl, hG]
  · obtain ⟨e, he, hF⟩ := exists_mem_ofChart hS F
    exact ⟨_, isOpen_ofChart.mem_nhds hF, fun G hG H hH h => eq_of_mem_ofChart he hG hH h⟩

/-- **Every manifold cut along `S` is the space of sides.** Under the same condition on `S`, a map
`π : X → M` exhibits `X` as `M` cut along `S` exactly when `X` is homeomorphic over `M` to the space
of sides. -/
theorem isCutAlongSurface_iff {X : Type*} [TopologicalSpace X] {π : X → M} :
    IsCutAlongSurface S π ↔ ∃ h : X ≃ₜ SideSpace S, ∀ x, proj (h x) = π x :=
  ⟨fun h => (h.existsUnique_homeomorph (isCutAlongSurface_proj hS)).exists,
    fun ⟨h, hh⟩ => (isCutAlongSurface_proj hS).of_homeomorph_over h hh⟩

end Published3.Links
