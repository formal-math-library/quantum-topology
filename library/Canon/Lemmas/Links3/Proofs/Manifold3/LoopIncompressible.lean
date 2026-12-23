import Canon.Lemmas.Links3.Proofs.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.SurfaceComponents
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Topology.ThreeManifold.Haken

/-!
# Surfaces without compressing discs in the two parts of the library

`Canon.IsLoopIncompressible S`, for a subset `S` of a 3-manifold, and `IsLoopIncompressibleSurface`,
for the inclusion of `S`, both say that a circle on a surface that bounds a disc outside the surface
bounds a disc on it, and both set aside spheres, projective planes and some discs.  The second one
sets aside the discs that are isotopic into the boundary, the first one those that are parallel to
it.  For a properly embedded surface of an irreducible 3-manifold, the setting of the notion, the
two agree; in any 3-manifold the second one implies the first.

## Main results

* `Published3.Links.isLoopIncompressible_iff`: the comparison for irreducible 3-manifolds.
* `Published3.Links.isLoopIncompressibleSurface_iff_and`: the comparison for all 3-manifolds.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Published3.Links

open Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The condition on curves: no compressing disc. -/
theorem isLoopIncompressible_iff_forall_not_isCompressingDisc :
    Manifold3.IsLoopIncompressible S ↔ ∀ f, ¬ IsCompressingDisc S f := by
  let e := Complex.closedBallHomeomorphEuclidean
  have he : ∀ p, ‖(e.symm p : ℂ)‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ := fun p => by
    rw [← Complex.norm_closedBallHomeomorphEuclidean, e.apply_symm_apply]
  constructor
  · rintro h f ⟨hf, hfS, hno⟩
    have hd : (f ∘ e) ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      rw [preimage_comp, hfS]
      exact Set.ext fun z => by simp [e, Complex.norm_closedBallHomeomorphEuclidean]
    have himg : (f ∘ e) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
        f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
      rw [← hd, ← hfS, preimage_comp, image_comp, image_preimage_eq _ e.surjective]
    have := h (f ∘ e) (hf.comp e.isEmbedding) hd
    rw [himg] at this
    exact hno ((boundsDisk_preimage_iff_boundsDiscIn (image_norm_eq_one_subset hfS)).1 this)
  · intro h d hd hdS
    refine (boundsDisk_preimage_iff_boundsDiscIn (image_norm_eq_one_subset hdS)).2 ?_
    have hS : (d ∘ e.symm) ⁻¹' S = {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
      rw [preimage_comp, hdS]
      exact Set.ext fun p => by simp [he p]
    have himg : (d ∘ e.symm) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
        d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      rw [← hS, ← hdS, preimage_comp, image_comp, image_preimage_eq _ e.symm.surjective]
    by_contra hno
    exact h (d ∘ e.symm) ⟨hd.comp e.symm.isEmbedding, hS, by rwa [himg]⟩

/-- A component of a properly embedded surface is properly embedded. -/
theorem isProperlyEmbeddedSurface_connectedComponentIn (hS : IsProperlyEmbeddedSurface S) {x : M}
    (hx : x ∈ S) : IsProperlyEmbeddedSurface (connectedComponentIn S x) := by
  refine hS.of_clopen (connectedComponentIn_subset S x)
    (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hS.isClosed x) ?_
  have ho := (hS.isSurface.isOpenEmbedding_inclusion_component hx).isOpen_range
  rw [range_inclusion] at ho
  have h := hS.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ ho.isClosed_compl
  convert h using 1
  exact Set.ext fun y => ⟨fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, h2, rfl⟩, fun ⟨z, hz, h⟩ => h ▸ ⟨z.2, hz⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- For the inclusion of a properly embedded surface the notion is a property of the subset. -/
theorem isLoopIncompressibleSurface_subtypeVal_iff_of_isProperlyEmbeddedSurface
    (hS : IsProperlyEmbeddedSurface S) :
    IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ↔
      (∀ x ∈ S, IsEmpty
        (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ RealProjectivePlane)) ∧
      (∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) →
        ¬ Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x)) ∧
      ∀ f, ¬ IsCompressingDisc S f := by
  have hr : range (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) = S := Subtype.range_coe
  let k := fun x : S => Manifold3.connectedComponentSubtypeHomeomorph x
  rw [← isLoopIncompressible_iff_forall_not_isCompressingDisc]
  constructor
  · intro h
    refine ⟨fun x hx => ⟨fun g => (h.not_sphere ⟨x, hx⟩).false ((k ⟨x, hx⟩).trans g)⟩,
      fun x hx => ⟨fun g => h.not_projectivePlane ⟨x, hx⟩
        (nonempty_homeomorph_realProjectivePlane_iff.1 ⟨(k ⟨x, hx⟩).trans g⟩)⟩, ?_, ?_⟩
    · rintro x hx ⟨g⟩ ⟨H, hH, hHe, hH0, hH1, hHb⟩
      refine h.not_pushed_into_boundary ⟨x, hx⟩ ⟨(k ⟨x, hx⟩).trans g⟩
        ⟨⟨fun p => H (k ⟨x, hx⟩ p.1, p.2), hH.comp (by fun_prop)⟩, fun y => hH0 (k ⟨x, hx⟩ y),
          fun t => (hHe t).comp (k ⟨x, hx⟩).isEmbedding, fun y => ?_, fun y hy t => ?_⟩
      · rw [← TopManifold.boundary_eq_modelBoundary]
        exact hH1 _
      · rw [← TopManifold.boundary_eq_modelBoundary] at hy ⊢
        exact hHb _ ((Manifold3.mem_boundary_connectedComponentIn_iff ⟨x, hx⟩ _).2 hy) t
    · have := h.bounds_disc
      rwa [hr] at this
  · rintro ⟨hs, hp, hd, hl⟩
    refine ⟨IsEmbedding.subtypeVal, fun x hx => ?_, fun x => ⟨fun g => (hs x x.2).false
      ((k x).symm.trans g)⟩, fun x hq => ?_, ?_, hr.symm ▸ hl⟩
    · rw [← TopManifold.boundary_eq_modelBoundary] at hx ⊢
      rw [TopManifold.boundary_eq_other_of_other hS.isSurface] at hx
      rw [TopManifold.boundary_eq_other_of_chartedSpace]
      exact (hS.mem_boundary_iff x).1 hx
    · obtain ⟨g⟩ := nonempty_homeomorph_realProjectivePlane_iff.2 hq
      exact (hp x x.2).false ((k x).symm.trans g)
    · rintro x ⟨g⟩ ⟨H, hH0, hHe, hH1, hHb⟩
      refine hd x x.2 ⟨(k x).symm.trans g⟩ ⟨fun p => H ((k x).symm p.1, p.2),
        H.continuous.comp (by fun_prop), fun t => (hHe t).comp (k x).symm.isEmbedding,
        fun c => ?_, fun c => ?_, fun c hc t => ?_⟩
      · refine (hH0 ((k x).symm c)).trans ?_
        exact congrArg Subtype.val (Manifold3.coe_connectedComponentSubtypeHomeomorph_symm x c)
      · rw [TopManifold.boundary_eq_modelBoundary]
        exact hH1 _
      · rw [TopManifold.boundary_eq_modelBoundary]
        refine hHb _ ?_ t
        rw [← TopManifold.boundary_eq_modelBoundary,
          Manifold3.coe_connectedComponentSubtypeHomeomorph_symm]
        exact (Manifold3.mem_boundary_connectedComponentIn_iff x c).1 hc

/-- **Surfaces without compressing discs.** In any 3-manifold the notion of this library is that of
the other one together with the condition that no component is a disc that is isotopic into the
boundary, even if it is not parallel to it. -/
theorem isLoopIncompressibleSurface_iff_and (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hS : IsProperlyEmbeddedSurface S) :
    IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ↔
      Canon.IsLoopIncompressible S ∧
        ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) →
          ¬ Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x) := by
  rw [isLoopIncompressibleSurface_subtypeVal_iff_of_isProperlyEmbeddedSurface hS]
  let e := Complex.closedBallHomeomorphEuclidean
  refine ⟨fun ⟨hs, hp, hd, hl⟩ => ⟨⟨hS, hl, hs, hp, fun x hx ⟨g⟩ hb => ?_⟩, hd⟩,
    fun ⟨h, hd⟩ => ⟨h.not_sphere, h.not_projectivePlane, hd, h.not_isCompressingDisc⟩⟩
  exact hd x hx ⟨g.trans e.symm⟩ (hb.isIsotopicIntoBoundary (.ofOther hM)
    (isProperlyEmbeddedSurface_connectedComponentIn hS hx).isSurface)

/-- **Surfaces without compressing discs.** For a properly embedded surface of an irreducible
3-manifold the two notions agree. -/
theorem isLoopIncompressible_iff (hirr : Canon.IsIrreducible M)
    (hS : IsProperlyEmbeddedSurface S) :
    Canon.IsLoopIncompressible S ↔
      IsLoopIncompressibleSurface (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) := by
  rw [isLoopIncompressibleSurface_iff_and hirr.1 hS, iff_self_and]
  rintro h x hx ⟨g⟩ hi
  exact h.not_boundaryParallel_disc x hx ⟨g.trans Complex.closedBallHomeomorphEuclidean⟩
    ((isIsotopicIntoBoundary_iff_isBoundaryParallel hirr
      (isProperlyEmbeddedSurface_connectedComponentIn hS hx) g).1 hi)

end Published3.Links
