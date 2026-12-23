/-
A cusped manifold with a subordinate ideal triangulation.
-/
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Charts
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Filling

/-!
# A cusped manifold with a subordinate triangulation

The space glued from the eight tetrahedra is a 3-manifold bounded by the torus of its one cusp,
its interior has a complete hyperbolic structure of finite volume made of two regular ideal
octahedra, and the eight tetrahedra are subordinate to the canonical decomposition, whose cells
are the translates of the octahedra.

## Main results

* `FundamentalShadowLink.OneComponent.exists_isSubordinate`
-/

noncomputable section

open Set
open scoped Manifold OnePoint
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FundamentalShadowLink.OneComponent

/-- A horoball system depends on a structure only through the group. -/
theorem isEqualVolumeSystem_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : CompleteStructure X} {k : ℕ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h : S.IsEqualVolumeSystem g) (e : Y ≃ₜ X) : (S.transport e).IsEqualVolumeSystem g := by
  obtain ⟨⟨B, hB⟩, hv⟩ := h
  exact ⟨⟨⟨B.meridian, B.longitude, B.isCuspBasis⟩, hB⟩, hv⟩

/-- **A subordinate triangulation exists**: the eight tetrahedra of the glued space, a manifold
with one torus of boundary, for a complete structure of finite volume on its interior. -/
theorem exists_isSubordinate :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True))
      (S : CompleteStructure
        ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))),
      S.volume < ⊤ ∧ triangulation.IsSubordinate S := by
  obtain ⟨F, S₀, G, hvol, hD, hp⟩ := exists_development
  obtain ⟨_, hint⟩ := exists_chartedSpace isOrientedIdeal.1 hD isOrientedIdeal
    (triangulation.cuspAt (false, 0) 0)
  obtain ⟨S', hΓ, hvol', hproj⟩ := exists_conjugate_structure S₀ reflection
  obtain ⟨g, hg⟩ := exists_cuspCoordinate_reflected hD
  refine ⟨inferInstance, S'.transport (Homeomorph.setCongr hint), lt_of_eq_of_lt hvol' hvol, ?_⟩
  refine isSubordinate_of_placement (isOctahedralPlacement_reflected hD hp hΓ hproj) (fun p => rfl)
    rfl (hg.trans ?_) (isEqualVolumeSystem_transport (isEqualVolumeSystem_reflected hD hp hΓ hg) _)
  rw [cuspVector, map_smul, placed, linearOf_one, LinearMap.id_apply, linearOf_mul,
    LinearMap.comp_apply]

end FundamentalShadowLink.OneComponent

end
