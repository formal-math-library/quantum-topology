import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Balls

/-!
# The spheres of the balls of a carving

Each piece of the body has exactly one ball, whose sphere consists of its part of the colours and
of the faces of the slabs of the piece. The other balls together are closed.

## Main definitions

* `Canon.Carving.ballSphere`

## Main results

* `Canon.Carving.exists_homeomorph_ballSphere`
* `Canon.Carving.slabFace_mem_ball`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace Carving

variable {W : Type} [TopologicalSpace W] (K : Carving W)

/-- The boundary of the body. -/
def paint : Set W := K.outer ∪ K.bandSides

/-- The sphere of the ball of a point. -/
def ballSphere (z : W) : Set W :=
  connectedComponentIn K.balls z ∩ (K.paint ∪ ⋃ p, range (slabFace K.slab p))

theorem slabsInBody' : SlabsInBody K.slab K.body K.paint := K.slabsInBody

/-- Both faces of a slab are in one ball. -/
theorem slabFace_mem_ball (i : Fin K.numSlabs) (b b' : Bool) (w w' : closedBall (0 : E2) 1) :
    slabFace K.slab (i, b') w' ∈ connectedComponentIn K.balls (slabFace K.slab (i, b) w) := by
  refine K.subset_ball _ (slabFace_mem_balls (K := K) _ _) ⟨?_, slabFace_mem_balls (K := K) _ _⟩
  have : PreconnectedSpace (closedBall (0 : E2) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (isPreconnected_range (K.slabsInBody.isEmbedding i).continuous).subset_connectedComponentIn
    ⟨(w, faceLevel b), rfl⟩ (K.slabsInBody.range_subset i) ⟨(w', faceLevel b'), rfl⟩

theorem range_slabFace_subset_ball {z : W} {p : Fin K.numSlabs × Bool}
    {w : closedBall (0 : E2) 1} (h : slabFace K.slab p w ∈ connectedComponentIn K.balls z) :
    range (slabFace K.slab p) ⊆ connectedComponentIn K.balls z :=
  range_slabFace_subset
    (mem_image_of_mem _ (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)) h

variable [T2Space W]

/-- The balls but one are closed together. -/
theorem isClosed_balls_sdiff {z : W} (hz : z ∈ K.balls) :
    IsClosed (K.balls \ connectedComponentIn K.balls z) := by
  have hC : connectedComponentIn K.balls z ∈ K.ballComponents := mem_image_of_mem _ hz
  convert (finite_ballComponents.subset (Set.sdiff_subset (t := {connectedComponentIn K.balls z})))
    |>.isClosed_biUnion fun D hD => isClosed_ballComponent hD.1 using 1
  ext y
  simp only [Set.mem_sdiff, mem_iUnion, mem_singleton_iff, exists_prop]
  refine ⟨fun ⟨hy, hn⟩ => ⟨_,
    ⟨mem_image_of_mem _ hy, fun e => hn (e ▸ mem_connectedComponentIn hy)⟩,
    mem_connectedComponentIn hy⟩, fun ⟨D, ⟨hD, hne⟩, hy⟩ => ⟨ballComponent_subset hD hy, fun h' =>
      hne (ballComponent_unique hD hC hy h')⟩⟩

omit [T2Space W] in
theorem isCompact_ball (z : W) : IsCompact (connectedComponentIn K.balls z) := by
  by_cases hz : z ∈ K.balls
  · obtain ⟨ψ⟩ := K.nonempty_homeomorph_ball z hz
    have : CompactSpace (connectedComponentIn K.balls z) := ψ.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  · rw [connectedComponentIn_eq_empty hz]
    exact isCompact_empty

theorem isClosed_ballSphere (z : W) : IsClosed (K.ballSphere z) := by
  refine (K.isCompact_ball z).isClosed.inter (K.slabsInBody.isClosed_surface.union
    (isClosed_iUnion_of_finite fun p => (isCompact_range ?_).isClosed))
  exact (K.slabsInBody.isEmbedding p.1).continuous.comp (by fun_prop)

/-- The sphere of a ball is a sphere. -/
theorem exists_homeomorph_ballSphere {z : W} (hz : z ∈ K.balls) :
    Nonempty (K.ballSphere z ≃ₜ sphere (0 : E3) 1) := by
  obtain ⟨ψ, hn⟩ := exists_ball_sphere (K := K) (mem_image_of_mem _ hz)
  have hiff : ∀ y : connectedComponentIn K.balls z,
      ‖(ψ y : E3)‖ = 1 ↔ (y : W) ∈ K.paint ∪ ⋃ p, range (slabFace K.slab p) := fun y =>
    (hn y).trans (by simp [paint])
  refine ⟨{
    toFun := fun y => ⟨ψ ⟨y, y.2.1⟩, mem_sphere_zero_iff_norm.2 ((hiff _).2 y.2.2)⟩
    invFun := fun v => ⟨ψ.symm ⟨v, sphere_subset_closedBall v.2⟩, (ψ.symm _).2,
      (hiff _).1 (by rw [ψ.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 v.2)⟩
    left_inv := fun y => Subtype.ext (by simp)
    right_inv := fun v => Subtype.ext (congrArg (Subtype.val : closedBall (0 : E3) 1 → E3)
      (ψ.apply_symm_apply ⟨(v : E3), sphere_subset_closedBall v.2⟩) :)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

/-- The pieces of what is left of the sphere of a ball off a closed set are open there. -/
theorem isClosed_ballSphere_sdiff_component {z : W} (hz : z ∈ K.balls) {G : Set W}
    (hG : IsClosed G) (x : W) :
    IsClosed (K.ballSphere z \ connectedComponentIn (K.ballSphere z \ G) x) ∧
      IsClosed (connectedComponentIn (K.ballSphere z \ G) x ∪ (G ∩ K.ballSphere z)) := by
  obtain ⟨χ⟩ := K.exists_homeomorph_ballSphere hz
  set S := K.ballSphere z
  have hS := K.isClosed_ballSphere z
  have : LocallyConnectedSpace (sphere (0 : E3) 1) := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyConnectedSpace S := χ.isOpenEmbedding.locallyConnectedSpace
  set O : Set S := Subtype.val ⁻¹' Gᶜ
  have hO : IsOpen O := hG.isOpen_compl.preimage continuous_subtype_val
  have hI : Subtype.val '' O = S \ G := by
    ext y
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ ⟨v.2, hv⟩, fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩⟩
  have hcomp : ∀ v : S, v ∈ O →
      connectedComponentIn (S \ G) v = Subtype.val '' connectedComponentIn O v := fun v hv => by
    rw [← hI]
    refine Subset.antisymm (fun y hy => ?_)
      ((IsInducing.subtypeVal.isPreconnected_image.2
        isPreconnected_connectedComponentIn).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hv))
          (image_mono (connectedComponentIn_subset _ _)))
    obtain ⟨u, -, rfl⟩ := connectedComponentIn_subset _ _ hy
    refine mem_image_of_mem _ (IsPreconnected.subset_connectedComponentIn
      (s := Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' O) (v : W)) ?_ ?_ ?_ hy)
    · rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
        ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))]
      exact isPreconnected_connectedComponentIn
    · exact mem_connectedComponentIn (mem_image_of_mem _ hv)
    · exact fun w hw => (Subtype.val_injective.mem_set_image).1 (connectedComponentIn_subset _ _ hw)
  by_cases hx : x ∈ S \ G
  · have hval : IsClosedEmbedding (Subtype.val : S → W) := hS.isClosedEmbedding_subtypeVal
    set T := connectedComponentIn O ⟨x, hx.1⟩
    have hT : IsOpen T := hO.connectedComponentIn
    rw [hcomp ⟨x, hx.1⟩ hx.2]
    refine ⟨?_, ?_⟩
    · convert hval.isClosedMap _ hT.isClosed_compl using 1
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
    · have hTc : IsClosed (T ∪ Oᶜ) := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        intro v hv
        simp only [mem_compl_iff, Set.mem_union, not_or, not_not] at hv
        refine ⟨connectedComponentIn O v, fun u hu h => ?_, hO.connectedComponentIn,
          mem_connectedComponentIn hv.2⟩
        rcases h with h | h
        · refine hv.1 ?_
          show v ∈ connectedComponentIn O ⟨x, hx.1⟩
          rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hu]
          exact mem_connectedComponentIn hv.2
        · exact h (connectedComponentIn_subset _ _ hu)
      convert hval.isClosedMap _ hTc using 1
      rw [image_union]
      congr 1
      ext y
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨y, h2⟩, not_not.2 h1, rfl⟩,
        fun ⟨v, h1, e⟩ => e ▸ ⟨not_not.1 h1, v.2⟩⟩
  · rw [connectedComponentIn_eq_empty hx, sdiff_empty, empty_union]
    exact ⟨hS, hG.inter hS⟩

end Carving

end Canon

end
