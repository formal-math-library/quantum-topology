/-
Essential tori in compact orientable 3-manifolds.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.OrientableTwoSided
import Canon.Lemmas.Links2.Proofs.Manifold.OrientableUniverse
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.TorusEnd
import Canon.Lemmas.Surface.BoundaryModels
import Canon.Manifold3.EssentialSurface
import Canon.Manifold3.EssentialTorus
import Canon.Surface.Torus

/-!
# Essential tori in compact orientable 3-manifolds

A torus that is properly embedded in a compact orientable 3-manifold misses the boundary and is
two-sided.  So the essential tori are the properly embedded tori that are incompressible, boundary
incompressible and not boundary parallel.

## Main results

* `Manifold3.isEssentialTorus_iff_of_orientation`
-/

open Set Topology TopologicalSpace
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {T : Set M}

/-- A properly embedded torus in a compact orientable 3-manifold is two-sided. -/
theorem isTwoSided_of_torus (hM : TopManifold.IsTopologicalManifold 3 M)
    (o : TopManifold.Orientation 3 M) (φ : T ≃ₜ Circle × Circle)
    (hT : IsProperlyEmbeddedSurface T) : IsTwoSided T := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  have := Published2.Links.Manifold.small_of_secondCountableTopology.{_, 0} M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph.{0} M
  have : CompactSpace (Shrink.{0} M) := e.compactSpace
  obtain ⟨o'⟩ := Published2.Links.Manifold.nonempty_orientation_of_homeomorph e o
  obtain ⟨τ⟩ : Nonempty (TopManifold.Orientation 2 (Circle × Circle)) := by
    simpa using (Manifold.isOrientableB_iff_nonempty_orientation (I := (𝓡 1).prod (𝓡 1))
      (M := Circle × Circle)).1 ⟨Surface.torusOrientation⟩
  obtain ⟨τ'⟩ := Published2.Links.Manifold.nonempty_orientation_of_homeomorph
    (φ.symm.trans (e.image T)) τ
  exact (isTwoSided_image_homeomorph_iff e).1
    (Checks.OrientableTwoSided.isTwoSided_of_orientation (hM.of_homeomorph e) o'
      (hT.image_homeomorph e) τ')

/-- **The essential tori of a compact orientable 3-manifold** are the properly embedded tori that
are incompressible, boundary incompressible and not boundary parallel. -/
theorem isEssentialTorus_iff_of_orientation (o : TopManifold.Orientation 3 M) :
    IsEssentialTorus T ↔ Nonempty (T ≃ₜ Circle × Circle) ∧ IsProperlyEmbeddedSurface T ∧
      IsIncompressible T ∧ IsBoundaryIncompressible T ∧ ¬ IsBoundaryParallel T := by
  constructor
  · rintro ⟨⟨c, hc, hT⟩, hd, hi, hp, -⟩
    have := hi.1.t2Space
    rw [TorusSlice.image_level_zero] at hT
    have he : IsEmbedding fun x : Circle × Circle => c (x, 0) :=
      hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
      { atlas := univ
        chartAt := fun y => (exists_chart_torus_plane y).choose
        mem_chart_source := fun y => (exists_chart_torus_plane y).choose_spec
        chart_mem_atlas := fun _ => mem_univ _ }
    refine ⟨⟨(Homeomorph.setCongr hT).symm.trans he.toHomeomorph.symm⟩, ?_, hi,
      isBoundaryIncompressible_of_disjoint hd, hp⟩
    rw [← hT]
    exact TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc
      (isCompact_range he.continuous).isClosed
  · rintro ⟨⟨φ⟩, hT, hi, -, hp⟩
    have : CompactSpace T := φ.symm.compactSpace
    obtain ⟨h, hh, h0, hn, -⟩ := isTwoSided_of_torus hi.1 o φ hT
    obtain ⟨c, hc, hc0⟩ :=
      exists_isOpenEmbedding_real_of_bicollarNhd (isCompact_iff_compactSpace.2 this) hh h0 hn
    refine ⟨⟨fun p => c (φ.symm p.1, p.2), hc.comp (φ.symm.isOpenEmbedding.prodMap .id), ?_⟩,
      disjoint_left.2 fun x hx hb => ?_, hi, hp,
      TorusEnd.not_exists_isClosedEmbedding_of_compactSpace T⟩
    · rw [TorusSlice.image_level_zero]
      simp only [hc0]
      exact (range_comp Subtype.val φ.symm).trans (by simp)
    · have hb' := (hT.mem_boundary_subtype_iff ⟨x, hx⟩).2 hb
      have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding φ.isOpenEmbedding ⟨x, hx⟩).2 hb'
      rwa [TopManifold.boundary_torus] at this

end Manifold3
