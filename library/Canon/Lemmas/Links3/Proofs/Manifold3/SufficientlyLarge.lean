import Canon.Bridge.Proofs.Manifold3.SufficientlyLarge
import Canon.Lemmas.Links3.Proofs.Manifold3.BoundaryParallelDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Components

/-!
# Sufficiently large 3-manifolds in the two parts of the library

`Canon.IsSufficientlyLarge` and `Manifold3.IsSufficientlyLarge` ask for a compact two-sided surface
that is incompressible and boundary incompressible. The second one asks for a connected surface, and
it sets aside the discs that are isotopic into the boundary, where the first one sets aside those
that are parallel to it. The two agree for irreducible 3-manifolds, the setting of the notion; in
general the second implies the first, and only a disc that is isotopic into the boundary without
being parallel to it could tell them apart.

## Main results

* `Published3.Links.isSufficientlyLarge_iff`: the comparison for irreducible 3-manifolds.
* `Published3.Links.isSufficientlyLarge_iff_or`: the comparison for all 3-manifolds.
-/

noncomputable section

open Set Metric Topology

namespace Published3.Links

open Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A component of a boundary incompressible surface is boundary incompressible. -/
theorem isBoundaryIncompressible_connectedComponentIn (h : IsBoundaryIncompressible S) {x : M}
    (hx : x ∈ S) (hC : IsProperlyEmbeddedSurface (connectedComponentIn S x)) :
    IsBoundaryIncompressible (connectedComponentIn S x) := by
  set C := connectedComponentIn S x
  have hι := h.properlyEmbedded.isSurface.isOpenEmbedding_inclusion_component hx
  have hb : ∀ y : C, y ∈ manifoldBoundary 2 C ↔
      inclusion (connectedComponentIn_subset S x) y ∈ manifoldBoundary 2 S := fun y =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding hι y).symm
  refine ⟨hC, fun a b ha hb' α hα hβ => ?_⟩
  obtain ⟨γ, hγ, ⟨F⟩⟩ := h.exists_boundary_path _ _ ((hb a).1 ha) ((hb b).1 hb')
    (α.map hι.continuous) (hι.injective.comp hα) hβ
  have hmem : ∀ q, (F q : M) ∈ C := fun q => by
    refine (connectedComponentIn_eq a.2).ge ?_
    refine (isPreconnected_range (f := fun q => (F q : M))
      (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
      ⟨(0, 0), ?_⟩ (range_subset_iff.2 fun q => (F q).2) ⟨q, rfl⟩
    simp
  let δ : Path a b :=
    { toFun := fun t => ⟨γ t, by simpa using hmem (1, t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg Subtype.val γ.source :)
      target' := Subtype.ext (congrArg Subtype.val γ.target :) }
  refine ⟨δ, fun t => (hb _).2 (hγ t), ⟨{
    toFun := fun q => ⟨F q, hmem q⟩
    continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext (congrArg Subtype.val (F.apply_zero t) :)
    map_one_left := fun t => Subtype.ext (congrArg Subtype.val (F.apply_one t) :)
    prop' := fun t s hs => Subtype.ext (congrArg Subtype.val (F.prop' t s hs) :) }⟩⟩

/-- A component of a closed two-sided incompressible surface is incompressible. -/
theorem isIncompressible_connectedComponentIn (h : IsIncompressible S) (h2 : IsTwoSided S) {x : M}
    (hx : x ∈ S) : IsIncompressible (connectedComponentIn S x) := by
  have hC := h2.isProperlyEmbeddedSurface_connectedComponentIn h.properlyEmbedded.isSurface
    h.properlyEmbedded.isClosed hx
  have hcomp : ∀ y ∈ connectedComponentIn S x,
      connectedComponentIn (connectedComponentIn S x) y = connectedComponentIn S x := fun y hy =>
    isPreconnected_connectedComponentIn.connectedComponentIn hy
  refine ⟨hC, h.isPi1Injective.connectedComponentIn x, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩ <;> rw [hcomp y hy]
  exacts [h.not_sphere x hx, h.not_projectivePlane x hx, h.not_boundaryParallel_disc x hx]

/-- A properly embedded disc that is not parallel to the boundary makes a 3-manifold sufficiently
large in the sense of the other part of the library. -/
theorem isSufficientlyLarge_of_disc (hM : IsTopologicalManifoldWithBoundary 3 M) {D : Set M}
    (hD : IsProperlyEmbeddedSurface D) (φ : D ≃ₜ closedBall (0 : ℂ) 1)
    (hp : ¬ IsBoundaryParallel D) : Canon.IsSufficientlyLarge M := by
  have := hM.t2Space
  have := hM.secondCountable
  let e := φ.trans Complex.closedBallHomeomorphEuclidean
  have : CompactSpace D := φ.symm.compactSpace
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace D := φ.contractibleSpace
  have hK : IsCompact D := isCompact_iff_compactSpace.2 inferInstance
  have hcomp : ∀ x ∈ D, connectedComponentIn D x = D := fun x hx =>
    connectedComponentIn_eq_self (isPreconnected_iff_preconnectedSpace.2 inferInstance) hx
  have hne : (manifoldBoundary 2 D).Nonempty :=
    ⟨e.symm ⟨EuclideanSpace.single 0 1, by simp⟩, by
      rw [← image_manifoldBoundary e.symm, e.symm.injective.mem_set_image]
      exact mem_manifoldBoundary_closedBall_iff.2 (by simp)⟩
  have hnoclosed : ∀ {Y : Type} [TopologicalSpace Y],
      manifoldBoundary 2 Y = ∅ → IsEmpty (D ≃ₜ Y) := fun {Y} _ hY =>
    ⟨fun f => hne.ne_empty (by rw [← image_manifoldBoundary f.symm, hY, image_empty])⟩
  refine ⟨hM, D, ⟨_, (φ.symm ⟨0, by simp⟩).2⟩, hK,
    NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected hM hK hD,
    ⟨hD, IsPi1Injective.of_simplyConnected, fun x hx => ?_, fun x hx => ?_, fun x hx _ => ?_⟩,
    .of_homeomorph_closedBall hD e⟩ <;> rw [hcomp x hx]
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact hnoclosed (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
  · exact hnoclosed (manifoldBoundary_eq_empty_iff.2
      RealProjectivePlane.isClosedTopologicalManifold.interior_eq_univ)
  · exact hp

/-- **Sufficiently large 3-manifolds.** A 3-manifold is sufficiently large in the sense of the other
part of the library exactly when it is so here or has a properly embedded disc that is isotopic into the
boundary without being parallel to it. -/
theorem isSufficientlyLarge_iff_or (hM : IsTopologicalManifoldWithBoundary 3 M) :
    Canon.IsSufficientlyLarge M ↔ Manifold3.IsSufficientlyLarge M ∨
      ∃ D : Set M, IsProperlyEmbeddedSurface D ∧ Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧
        Manifold3.IsIsotopicIntoBoundary D ∧ ¬ IsBoundaryParallel D := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h.toOther)
    fun ⟨D, hD, ⟨φ⟩, _, hp⟩ => isSufficientlyLarge_of_disc hM hD φ hp⟩
  obtain ⟨-, S, ⟨x, hx⟩, hK, h2, hinc, hb⟩ := h
  have hS := hinc.properlyEmbedded
  have hC := isIncompressible_connectedComponentIn hinc h2 hx
  have hCK : IsCompact (connectedComponentIn S x) := hK.of_isClosed_subset
    (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hS.isClosed x)
    (connectedComponentIn_subset S x)
  by_cases hd : Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
      Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x)
  · refine .inr ⟨_, hC.properlyEmbedded, hd.1, hd.2, fun hp => ?_⟩
    obtain ⟨φ⟩ := hd.1
    exact hinc.not_boundaryParallel_disc x hx
      ⟨φ.trans Complex.closedBallHomeomorphEuclidean⟩ hp
  · exact .inl ⟨_, Manifold3.IsSufficientlyLarge.isWitness_of_other (.ofOther hM) hCK
      (isConnected_connectedComponentIn_iff.2 hx) (h2.connectedComponentIn hS.isSurface hx) hC
      (isBoundaryIncompressible_connectedComponentIn hb hx hC.properlyEmbedded)
      fun hφ hi => hd ⟨hφ, hi⟩⟩

/-- **Sufficiently large 3-manifolds.** For irreducible 3-manifolds the two notions agree. -/
theorem isSufficientlyLarge_iff (hirr : Canon.IsIrreducible M) :
    Canon.IsSufficientlyLarge M ↔ Manifold3.IsSufficientlyLarge M := by
  refine (isSufficientlyLarge_iff_or hirr.1).trans (or_iff_left ?_)
  rintro ⟨D, hD, ⟨φ⟩, hi, hp⟩
  exact hp ((isIsotopicIntoBoundary_iff_isBoundaryParallel hirr hD φ).1 hi)

end Published3.Links
