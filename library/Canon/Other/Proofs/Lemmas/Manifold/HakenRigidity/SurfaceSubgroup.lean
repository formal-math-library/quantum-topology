import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.NotFree
import Canon.Other.Proofs.Lemmas.Manifold.LocalHomeomorphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCover
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.GroupTheory.Index

/-!
# Closed surface groups inside closed surface groups

The covering of a closed surface belonging to a subgroup of infinite index is not compact, so the
subgroup is free as soon as it is finitely presented. So a subgroup isomorphic to a nontrivial
group of a closed surface, which is never free, has finite index.

## Main results

* `Canon.finiteIndex_range_of_isClosedTopologicalManifold_two`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- An injective homomorphism from the nontrivial group of a closed connected surface to that of
another has image of finite index. -/
theorem finiteIndex_range_of_isClosedTopologicalManifold_two {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [ConnectedSpace A] [ConnectedSpace B]
    (hA : IsClosedTopologicalManifold 2 A) (hB : IsClosedTopologicalManifold 2 B) {a : A} {b : B}
    (φ : FundamentalGroup A a →* FundamentalGroup B b) (hφ : Injective φ)
    [Nontrivial (FundamentalGroup A a)] : φ.range.FiniteIndex := by
  have := hA.compactSpace; have := hA.t2Space; have := hA.secondCountable
  have := hB.compactSpace; have := hB.t2Space; have := hB.secondCountable
  obtain ⟨csA, hsA⟩ := exists_chartedSpace_isManifold_of_surface hA.interior_eq_univ
  obtain ⟨csB, hsB⟩ := exists_chartedSpace_isManifold_of_surface hB.interior_eq_univ
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) B
  have : PathConnectedSpace B := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p₀, hp₀, hp₀s, _, _⟩ := exists_simplyConnected_covering (X := B) fun y => by
    obtain ⟨V, hV, hl⟩ := exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 2)) (U := univ)
      isOpen_univ (⟨y, trivial⟩ : (univ : Set B))
    let s : C(B, (univ : Set B)) := ⟨fun z => ⟨z, trivial⟩, by fun_prop⟩
    exact ⟨s ⁻¹' V, s.continuous.continuousAt.preimage_mem_nhds hV, fun c l hl' =>
      (hl _ (l.map s.continuous) fun t => hl' (mem_range_self t)).map
        ⟨Subtype.val, continuous_subtype_val⟩⟩
  have hq₀ := isQuotientCoveringMap_deckTransformations hp₀ hp₀s
  obtain ⟨e₀, he₀⟩ := hp₀s b
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : FundamentalGroup B b →* (deckTransformations p₀)ᵐᵒᵖ, Injective Φ :=
    ⟨_, hq₀.fundamentalGroupToMulOpposite_injective (x := b) ⟨e₀, he₀⟩⟩
  set K := (φ.range.map Φ).unop
  obtain ⟨π, hq, hπ, _, hπq⟩ := hq₀.exists_subgroupCover K
  set q : E → MulAction.orbitRel.Quotient K E := Quotient.mk (MulAction.orbitRel K E)
  by_cases hY : CompactSpace (MulAction.orbitRel.Quotient K E)
  · -- the fibre of a compact covering is finite, and the cosets map injectively to it
    have hfin : (π ⁻¹' {b}).Finite := (isClosed_singleton.preimage hπ.continuous).isCompact.finite
      (((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hπ).mono
        (subset_univ _)).isDiscrete_of_image
          ((subsingleton_singleton.anti (image_preimage_subset π {b})).isDiscrete))
    have := hfin.to_subtype
    let f : FundamentalGroup B b ⧸ φ.range → π ⁻¹' {b} := fun c =>
      ⟨q ((Φ c.out).unop • e₀), by rw [mem_preimage, hπq, hq₀.map_smul, he₀, mem_singleton_iff]⟩
    have : Finite (FundamentalGroup B b ⧸ φ.range) := Finite.of_injective f fun c d hcd => by
      obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1 (congrArg Subtype.val hcd)
      have he : (h : deckTransformations p₀) * (Φ d.out).unop = (Φ c.out).unop :=
        hq₀.isCancelSMul.right_cancel _ _ e₀ ((mul_smul _ _ _).trans hh)
      obtain ⟨g, hg, hgh⟩ := Subgroup.mem_map.1 (Subgroup.mem_unop.1 h.2)
      have key : d.out * g = c.out := hΦ (MulOpposite.unop_injective (by
        rw [map_mul, MulOpposite.unop_mul, hgh, MulOpposite.unop_op, he]))
      rw [← c.out_eq, ← d.out_eq, eq_comm]
      refine QuotientGroup.eq.2 ?_
      rwa [← key, inv_mul_cancel_left]
    exact Subgroup.finiteIndex_of_finite_quotient
  · -- a covering that is not compact has free group
    exfalso
    have : NoncompactSpace (MulAction.orbitRel.Quotient K E) := not_compactSpace_iff.1 hY
    obtain ⟨_, _, -⟩ : ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (MulAction.orbitRel.Quotient K E))
        (_ : IsManifold (𝓡 2) ∞ (MulAction.orbitRel.Quotient K E)),
          IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π :=
      hπ.exists_isManifold_pullback
    have : PathConnectedSpace (MulAction.orbitRel.Quotient K E) :=
      hq.surjective.pathConnectedSpace hq.toIsQuotientMap.continuous
    have : SecondCountableTopology E := secondCountableTopology_of_isCoveringMap hp₀
    have : SecondCountableTopology (MulAction.orbitRel.Quotient K E) :=
      hq.toIsQuotientMap.secondCountableTopology hq.isCoveringMap.isLocalHomeomorph.isOpenMap
    let f : FundamentalGroup A a →* (↥K)ᵐᵒᵖ := MonoidHom.mk'
      (fun c => .op ⟨(Φ (φ c)).unop, Subgroup.mem_unop.2 (by
        rw [MulOpposite.op_unop]; exact Subgroup.mem_map_of_mem _ ⟨c, rfl⟩)⟩)
      fun c d => MulOpposite.unop_injective (Subtype.ext (by
        show (Φ (φ (c * d))).unop = (Φ (φ d)).unop * (Φ (φ c)).unop
        rw [map_mul, map_mul, MulOpposite.unop_mul]))
    have hf : Bijective f := by
      refine ⟨fun c d hcd => hφ (hΦ (MulOpposite.unop_injective ?_)), fun k => ?_⟩
      · exact congrArg (fun k : (↥K)ᵐᵒᵖ => (k.unop : deckTransformations p₀)) hcd
      · obtain ⟨g, ⟨c, rfl⟩, hg⟩ := Subgroup.mem_map.1 (Subgroup.mem_unop.1 k.unop.2)
        exact ⟨c, MulOpposite.unop_injective (Subtype.ext (congrArg MulOpposite.unop hg :))⟩
    set Ψ := hq.fundamentalGroupToMulOpposite (x := q e₀) ⟨e₀, rfl⟩
    let e : FundamentalGroup A a ≃* FundamentalGroup (MulAction.orbitRel.Quotient K E) (q e₀) :=
      (MulEquiv.ofBijective f hf).trans (MulEquiv.ofBijective Ψ
        ⟨hq.fundamentalGroupToMulOpposite_injective ⟨e₀, rfl⟩,
          hq.fundamentalGroupToMulOpposite_surjective ⟨e₀, rfl⟩⟩).symm
    have free : ∀ {ι : Type} [Finite ι] (w : FreeGroup ι),
        FundamentalGroup A a ≃* PresentedGroup {w} → IsFreeGroup (FundamentalGroup A a) :=
      fun w c => by
        have := isFreeGroup_of_noncompact_surface_of_presentation (I := 𝓡 2)
          finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint)
          (Set.finite_singleton w) (e.symm.trans c)
        exact IsFreeGroup.ofMulEquiv e.symm
    rcases (SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2) finrank_euclideanSpace_fin
      (fun y => by simp [ModelWithCorners.interior_eq_univ]) a).1 with ⟨g, ⟨c⟩⟩ | ⟨k, hk, ⟨c⟩⟩
    · have := free _ c
      obtain rfl := SurfaceWord.eq_zero_of_mulEquiv_orientableWord c
      have : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) :=
        subsingleton_of_forall_eq 1 (DFunLike.congr_fun
          (PresentedGroup.ext (φ := MonoidHom.id _) (ψ := 1) fun i => i.1.elim0))
      exact not_subsingleton (FundamentalGroup A a) c.toEquiv.subsingleton
    · have := free _ c
      exact (SurfaceWord.not_mulEquiv_squaresWord hk).false c

end Canon
