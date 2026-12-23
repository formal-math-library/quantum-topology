/-
The bundle over the boundary of a cut.
-/
import Canon.Lemmas.ChernSimons.FieldGroupoid

/-!
# The bundle over the boundary of a cut

The boundary of a manifold cut along a surface is the disjoint union of the old boundary and of two
copies of the surface. So the bundle over it is the disjoint union of the bundle over the old
boundary and of two copies of the bundle over the surface.

## Main results

* `Supplements.ChernSimons.bijective_cutMap`
-/

open Function Set ChernSimons
open scoped Manifold ContDiff

namespace Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)

/-- The maps of the old boundary and of the two copies of the surface are together a bijection onto
the boundary of the cut manifold. -/
theorem bijective_cutBase :
    Bijective (Sum.elim C.old.base (Sum.elim C.plus.base C.minus.base)) := by
  obtain ⟨Φ, hΦ, -⟩ := C.exists_diffeomorph_boundary
  exact hΦ ▸ Φ.bijective

/-- The bundle maps over them are together a bijection onto the bundle over the boundary of the cut
manifold. -/
theorem bijective_cutMap :
    Bijective (Sum.elim C.old.map (Sum.elim C.plus.map C.minus.map)) := by
  have hb := bijective_cutBase C
  refine ⟨C.old.injective_map.sumElim (C.plus.injective_map.sumElim C.minus.injective_map
    fun p q h => ?_) fun p => ?_, fun q => ?_⟩
  · exact Sum.inl_ne_inr (Sum.inr_injective (hb.1 (a₁ := .inr (.inl _)) (a₂ := .inr (.inr _))
      ((C.plus.proj_map p).symm.trans ((congrArg _ h).trans (C.minus.proj_map q)))))
  · rintro (q | q) h
    · exact Sum.inl_ne_inr (hb.1 (a₁ := .inl _) (a₂ := .inr (.inl _))
        ((C.old.proj_map p).symm.trans ((congrArg _ h).trans (C.plus.proj_map q))))
    · exact Sum.inl_ne_inr (hb.1 (a₁ := .inl _) (a₂ := .inr (.inr _))
        ((C.old.proj_map p).symm.trans ((congrArg _ h).trans (C.minus.proj_map q))))
  · obtain ⟨y | y | y, hy⟩ := hb.2 (C.cut.boundary.bundle.proj q)
    · obtain ⟨p, hp⟩ := PrincipalBundle.mem_range_of_proj C.old.mem_connectionMaps.2.1
        C.old.proj_map ⟨y, hy⟩
      exact ⟨.inl p, hp⟩
    · obtain ⟨p, hp⟩ := PrincipalBundle.mem_range_of_proj C.plus.mem_connectionMaps.2.1
        C.plus.proj_map ⟨y, hy⟩
      exact ⟨.inr (.inl p), hp⟩
    · obtain ⟨p, hp⟩ := PrincipalBundle.mem_range_of_proj C.minus.mem_connectionMaps.2.1
        C.minus.proj_map ⟨y, hy⟩
      exact ⟨.inr (.inr p), hp⟩

end Supplements.ChernSimons
