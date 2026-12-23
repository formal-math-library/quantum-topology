/-
Essential surfaces with a boundary slope, tested on discs.
-/
import Canon.Bridge.Proofs.Slope.DiscPaths
import Canon.Knot.StateSurface.Proofs.EssentialByDiscs
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Links.Proofs.Knot.HasBoundarySlope

/-!
# Essential surfaces and boundary compressing discs

The boundary condition of `Manifold3.IsEssentialSurface` is put on the simple arcs of the surface.
For a surface with a boundary slope in an oriented 3-manifold bounded by a torus, such as the
exterior of a knot in the 3-sphere, it says the same as the condition on discs: the surface has no
boundary compressing disc.

## Main results

* `Manifold3.isBoundaryIncompressible_iff_isDiscBoundaryIncompressible`: the two conditions.
* `Manifold3.isEssentialSurface_iff_isDiscBoundaryIncompressible`: essential surfaces.
* `Knot.Tube.HasBoundarySlope.isEssentialSurface_iff`: surfaces in the exterior of a knot.
-/

noncomputable section

open Function Set Topology
open scoped Manifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
  (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
  {T : Canon.Torus → M} (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M)
  {r : OnePoint ℚ}

include hM o hT hTr in
/-- **Arcs and discs.**  A two-sided surface without compressing discs that has a boundary slope in
an oriented 3-manifold bounded by a torus is boundary-incompressible if and only if it has no
boundary compressing disc. -/
theorem isBoundaryIncompressible_iff_isDiscBoundaryIncompressible {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h2 : Canon.IsTwoSided S)
    (hl : IsLoopIncompressible S) (hrep : ∀ a ∈ T ⁻¹' S,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) a)) :
    IsBoundaryIncompressible S ↔ IsDiscBoundaryIncompressible S := by
  have := hM.t2Space
  have hP := TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface hS h2.toManifold3 hM
  have hinj := (isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther hP h2).1 hl
  exact ⟨fun h => SkeinStructure.StateSurface.isDiscBoundaryIncompressible_of_rel hM hS
    (h.rel_of_isRepresentedBy hM o hS h2 hinj hT hTr hrep), fun h =>
    (h.rel_of_isRepresentedBy hM o hS h2 hinj hT hTr hrep)
      |>.isBoundaryIncompressible_of_isProperSubmanifold hS rfl⟩

include hM o hT hTr in
/-- **Essential surfaces tested on discs.**  A surface with a boundary slope in an oriented
3-manifold bounded by a torus is essential if and only if it has neither compressing discs nor
boundary compressing discs or, when it is one-sided, the boundary of a tubular neighbourhood of it
has none. -/
theorem isEssentialSurface_iff_isDiscBoundaryIncompressible {S : Set M} (hne : (T ⁻¹' S).Nonempty)
    (hrep : ∀ a ∈ T ⁻¹' S,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) a)) :
    IsEssentialSurface S ↔ IsProperlyEmbeddedSurface S ∧
      (IsTwoSided S → IsLoopIncompressible S ∧ IsDiscBoundaryIncompressible S) ∧
      (¬ IsTwoSided S → ∃ D : Set M, IsTubularBoundary S D ∧ IsProperlyEmbeddedSurface D ∧
        IsLoopIncompressible D ∧ IsDiscBoundaryIncompressible D) := by
  have := hM.t2Space
  have htwo : ∀ hS : IsProperlyEmbeddedSurface S, IsTwoSided S →
      (IsLoopIncompressible S ∧ IsBoundaryIncompressible S ↔
        IsLoopIncompressible S ∧ IsDiscBoundaryIncompressible S) := fun hS h =>
    and_congr_right fun hl => isBoundaryIncompressible_iff_isDiscBoundaryIncompressible hM o hT hTr
      hS (h.toOther hM (TopManifold.IsProperSubmanifold.isTopologicalManifold hS hM)) hl hrep
  have hone : ∀ (hS : IsProperlyEmbeddedSurface S) (D : Set M), IsTubularBoundary S D →
      IsProperlyEmbeddedSurface D → (IsLoopIncompressible D ∧ IsBoundaryIncompressible D ↔
        IsLoopIncompressible D ∧ IsDiscBoundaryIncompressible D) := fun hS D hSD hD =>
    and_congr_right fun hl => isBoundaryIncompressible_iff_isDiscBoundaryIncompressible hM o hT hTr
      hD (hSD.isTwoSided_other hM.toOther hD) hl
      (hSD.isRepresentedBy hM hS hD hT hTr hne hrep).2
  constructor
  · rintro ⟨hS, -, h1, h2, -⟩
    refine ⟨hS, fun h => (htwo hS h).1 (h1 h), fun h => ?_⟩
    obtain ⟨D, hSD, hD, hDl⟩ := h2 h
    exact ⟨D, hSD, hD, (hone hS D hSD hD).1 hDl⟩
  · rintro ⟨hS, h1, h2⟩
    refine ⟨hS, hne.image T |>.mono (image_preimage_subset T S), fun h => (htwo hS h).2 (h1 h),
      fun h => ?_, hM⟩
    obtain ⟨D, hSD, hD, hDl⟩ := h2 h
    exact ⟨D, hSD, hD, (hone hS D hSD hD).2 hDl⟩

end Manifold3

namespace Knot.Tube

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Essential surfaces of a knot, tested on discs.**  A surface with a boundary slope in the
exterior of a knot in the 3-sphere is essential if and only if it has neither compressing discs nor
boundary compressing discs or, when it is one-sided, the boundary of a tubular neighbourhood of it
has none. -/
theorem HasBoundarySlope.isEssentialSurface_iff {T : Tube K} {S : Set ↥T.exterior} {p q : ℤ}
    (h : T.HasBoundarySlope (Manifold.sphereOrientation 3) S p q) :
    Manifold3.IsEssentialSurface S ↔
      (Manifold3.IsTwoSided S →
        Manifold3.IsLoopIncompressible S ∧ Manifold3.IsDiscBoundaryIncompressible S) ∧
      (¬ Manifold3.IsTwoSided S → ∃ D : Set ↥T.exterior, Manifold3.IsTubularBoundary S D ∧
        Manifold3.IsProperlyEmbeddedSurface D ∧ Manifold3.IsLoopIncompressible D ∧
        Manifold3.IsDiscBoundaryIncompressible D) := by
  obtain ⟨-, -, hS, hcurves⟩ := h
  obtain ⟨x, hx⟩ := hcurves.1
  have hpq := (hcurves.2 x hx).1
  obtain ⟨hne, hrep⟩ :=
    (Published.Links.BoundarySlope.hasSlopeCurves_iff T (.inl rfl) hpq).1 hcurves
  obtain ⟨r, hr⟩ : ∃ r, Canon.Slope.ofRat r = Canon.Slope.ofCoprime p q hpq := by
    obtain ⟨r, _, hr⟩ := Canon.exists_ofRat_isRepresentedBy
      (Canon.isNontrivialSimpleClosedCurve_range_torusCurve hpq)
    exact ⟨r, hr.symm⟩
  -- the boundary torus
  let b : Canon.Torus → ↥T.exterior := fun t => T.boundaryTorusHomeomorph t
  have hb : IsEmbedding b := IsEmbedding.subtypeVal.comp T.boundaryTorusHomeomorph.isEmbedding
  have hbr : range b = TopManifold.boundary 3 ↥T.exterior :=
    (T.boundaryTorusHomeomorph.surjective.range_comp _).trans Subtype.range_val
  have hpre : T.boundaryParam 0 1 ⁻¹' (Subtype.val '' S) = b ⁻¹' S := by
    have hval : ∀ t, T.boundaryParam 0 1 t = (b t : Metric.sphere _ _) := fun t => by
      simp [b, boundaryParam, circleTube, coe_boundaryTorusHomeomorph]
    ext t
    rw [mem_preimage, hval, Subtype.val_injective.mem_set_image]
    rfl
  rw [hpre, ← hr] at hrep
  rw [hpre] at hne
  have hM : TopManifold.IsTopologicalManifold 3 ↥T.exterior := T.isTopologicalManifold_exterior
  obtain ⟨o⟩ := Manifold3.nonempty_orientation_of_sphere hM
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := K.pathConnectedSpace_complement_sphere
  have := T.pathConnectedSpace_exterior
  exact (Manifold3.isEssentialSurface_iff_isDiscBoundaryIncompressible hM o hb hbr hne hrep).trans
    (and_iff_right hS)

end Knot.Tube
