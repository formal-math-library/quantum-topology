/-
The frontier of the cusp part of a level of a tower.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CuspFrontier
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.BoundaryMove
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspChart
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.Ball

/-!
# The frontier of the cusp part of a level

The cusp part of a level is a compact surface in the boundary: finitely many tori, annuli and
rectangles. So near a point of its frontier what is outside is connected, and as lifts of
rectangles are compact, a lifted component that is not compact has nothing of the frontier but
sides.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.outside_connected`
* `Manifold3.Hyperbolisation.IsTowerShape.cusp_sides`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Filter TopManifold Canon

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C L P : Set E}

omit [NormedSpace ℝ E] in
/-- A point of the closure of the boundary outside the cusp part is in the outer boundary. -/
theorem mem_outerBoundary_of_mem_closure {x : A}
    (hx : x ∈ closure (boundary 3 A \ Subtype.val ⁻¹' C)) : (x : E) ∈ outerBoundary A C := by
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val
    (mem_image_of_mem _ hx))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨mem_image_of_mem _ hy.1, hy.2⟩

/-- Points of the cusp part have disc neighbourhoods in it. -/
theorem IsTowerShape.hasDiscNhds (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L) :
    HasDiscNhds C := by
  intro y
  set K := connectedComponentIn C y.1
  have hI : HasArcNhds (Icc (-1 : ℝ) 1) := hasArcNhds_of_ordConnected ordConnected_Icc fun t _ => by
    rcases eq_or_ne t 1 with rfl | ht
    · exact ⟨-1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, ht.symm⟩
  have hK : HasDiscNhds K := by
    rcases hs.cusp_cases _ y.2 with ⟨-, ⟨e⟩⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact hasDiscNhds_circle_prod_circle.homeomorph e
    · exact (hasArcNhds_circle.prod hI).homeomorph e
    · exact (hI.prod hI).homeomorph e
  obtain ⟨γ, hγ, hγy⟩ := hK ⟨y, mem_connectedComponentIn y.2⟩
  have hKC : K ⊆ C := connectedComponentIn_subset _ _
  have hCc : IsClosed C := (GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed
  have hKclosed : ∀ z ∈ C, IsClosed (connectedComponentIn C z) := fun z hz =>
    isClosed_of_closure_subset <| isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz))
        (closure_minimal (connectedComponentIn_subset _ _) hCc)
  set 𝒦 := {K' | ∃ z ∈ C, K' = connectedComponentIn C z} \ {K}
  have hrest : IsClosed (⋃₀ 𝒦) := by
    rw [sUnion_eq_biUnion]
    refine ((finite_cuspComponents h.cusp).subset sdiff_subset).isClosed_biUnion ?_
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact hKclosed z hz
  have hy : (y : E) ∉ ⋃₀ 𝒦 := by
    rintro ⟨_, ⟨⟨z, hz, rfl⟩, hne⟩, hyz⟩
    exact hne (connectedComponentIn_eq hyz)
  have hnhds : (Subtype.val ⁻¹' K : Set C) ∈ 𝓝 y := by
    refine mem_of_superset ((hrest.isOpen_compl.preimage continuous_subtype_val).mem_nhds hy)
      fun z hz => ?_
    by_contra hzK
    exact hz ⟨_, ⟨⟨z, z.2, rfl⟩, fun he => hzK
      (show (z : E) ∈ K from he ▸ mem_connectedComponentIn z.2)⟩, mem_connectedComponentIn z.2⟩
  refine ⟨inclusion hKC ∘ γ, (IsEmbedding.inclusion hKC).comp hγ, ?_⟩
  rw [range_comp]
  have hm := image_mem_map (m := inclusion hKC) hγy
  rwa [(IsEmbedding.inclusion hKC).map_nhds_of_mem _ (by rwa [range_inclusion])] at hm

/-- **The cusp part is a subsurface**: near a point of its frontier what is outside is
connected. -/
theorem IsTowerShape.outside_connected (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L) :
    ∀ x ∈ (Subtype.val ⁻¹' C ∩ closure (boundary 3 A \ Subtype.val ⁻¹' C) : Set A),
      ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ U ∧
        IsPreconnected (N ∩ (boundary 3 A \ Subtype.val ⁻¹' C)) := by
  intro x hx U hU
  let X : Set A := boundary 3 A
  have hb : ∀ y : A, (y : E) ∈ C → y ∈ X := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := h.cusp_subset hy
    exact Subtype.ext hzy ▸ hz
  let k : X ≃ₜ setBoundary A := IsEmbedding.subtypeVal.homeomorphImage _
  have hX : HasPlaneCharts X := fun q => by
    obtain ⟨e, he⟩ := hasPlaneCharts_setBoundary h.isManifold (k q)
    exact ⟨k.toOpenPartialHomeomorph.trans e, by simpa using he⟩
  let C' : Set X := {q | ((q : A) : E) ∈ C}
  have hCA : C ⊆ A := h.cusp_subset.trans (setBoundary_subset A)
  let j : C ≃ₜ C' :=
    { toFun := fun z => ⟨⟨⟨z, hCA z.2⟩, hb _ z.2⟩, z.2⟩
      invFun := fun q => ⟨q.1.1.1, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hout : Subtype.val '' C'ᶜ = X \ Subtype.val ⁻¹' C := by
    ext y
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
  have hcl : (⟨x, hb x hx.1⟩ : X) ∈ closure C'ᶜ := by
    rw [closure_subtype, hout]
    exact hx.2
  obtain ⟨N₀, hN₀, hN₀U, hN₀c⟩ := exists_nhds_isPreconnected_diff hX (C := C') (x := ⟨x, hb x hx.1⟩)
    hx.1 hcl ((hs.hasDiscNhds h).homeomorph j)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).1 hN₀
  refine ⟨U ∩ V ∪ Subtype.val '' N₀, mem_of_superset (inter_mem hU hV) subset_union_left,
    union_subset inter_subset_left (image_subset_iff.2 hN₀U), ?_⟩
  convert hN₀c.image Subtype.val continuous_subtype_val.continuousOn using 1
  ext y
  constructor
  · rintro ⟨hy | ⟨q, hq, rfl⟩, hyX, hyC⟩
    · exact ⟨⟨y, hyX⟩, ⟨hVN hy.2, hyC⟩, rfl⟩
    · exact ⟨q, ⟨hq, hyC⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hqC⟩, rfl⟩
    exact ⟨.inr (mem_image_of_mem _ hq), q.2, hqC⟩

/-- **A lifted cusp component that is not compact meets the closure of the boundary outside the
cusp part only in sides.** -/
theorem IsTowerShape.cusp_sides (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    (W : Type) [TopologicalSpace W] (p : W → A) (hp : IsUniversalCover p) :
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' C),
      ¬ IsCompact (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) →
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w ∩
          p ⁻¹' (closure (boundary 3 A \ Subtype.val ⁻¹' C)) ⊆
        p ⁻¹' (Subtype.val ⁻¹' L) := by
  intro w hw hnc z hz
  set K : Set A := Subtype.val ⁻¹' C
  set Q := connectedComponentIn (p ⁻¹' K) w
  have hzC : (p z : E) ∈ C := connectedComponentIn_subset (p ⁻¹' K) w hz.1
  have hzO : (p z : E) ∈ outerBoundary A C := mem_outerBoundary_of_mem_closure hz.2
  have hQz : connectedComponentIn (p ⁻¹' K) z = Q := (connectedComponentIn_eq hz.1).symm
  set Z := connectedComponentIn C (p z : E)
  have hzZ : (p z : E) ∈ Z := mem_connectedComponentIn hzC
  rcases hs.cusp_cases _ hzC with ⟨hdis, -⟩ | ⟨e, he⟩ | ⟨e, -⟩
  · exact absurd (.inr hzO) (disjoint_left.1 hdis hzZ)
  · obtain ⟨v, hv⟩ := e.surjective ⟨_, hzZ⟩
    have hv' : (e v : E) = p z := congrArg Subtype.val hv
    show (p z : E) ∈ L
    rw [← hv', (he v).1, ← (he v).2, hv']
    exact hzO
  · refine absurd ?_ hnc
    have := h.isManifold.locallyPathConnectedSpace
    have hCA : C ⊆ A := h.cusp_subset.trans (setBoundary_subset A)
    obtain ⟨hT, eT, -⟩ := exists_component_homeomorph hCA hzC
    have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
    have := (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
    have := (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨ψ, -⟩ := hp.exists_chart hs.injective hzC hT
      (IsCoveringMap.id.homeomorph_comp (e.trans eT)) (e.trans eT).surjective
    rw [← hQz, isCompact_iff_compactSpace]
    exact ψ.compactSpace

end Manifold3.Hyperbolisation
