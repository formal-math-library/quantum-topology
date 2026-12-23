import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.DiscSuture

/-!
# Discs in the outer pattern of a cornered cut

Pieces with disjoint sides make one pattern. When this goes by a homeomorphism onto the outer
pattern of a cornered cut and the pieces are taut, a disc in the edge off the filled sutures that
holds a suture component comes from one piece, so its edge component is a sphere with one suture
and nothing to fill.

Original definition: the disc hypothesis in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.Piece.isSum_iUnion`
* `Canon.Sutured.Piece.outerDiscsClean_of_isTransport`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Pieces with disjoint sides make one pattern. -/
theorem isSum_iUnion {ι : Type*} (Q : ι → Piece N)
    (hd : Pairwise (Disjoint on fun i => (Q i).side)) :
    Pattern.IsSum ⟨⋃ i, (Q i).side, ⋃ i, (Q i).edge, ⋃ i, (Q i).sutures, ⋃ i, (Q i).filled⟩
      (fun i => (Q i).pattern) := by
  have hes : ∀ i, (Q i).edge ⊆ (Q i).side := fun i x (hx : (Q i).height x = 0) => hx.ge
  have key : ∀ {A : ι → Set N}, (∀ j, A j ⊆ (Q j).edge) → ∀ i, ∀ x ∈ (Q i).side,
      x ∈ A i ↔ x ∈ ⋃ j, A j := fun {A} hA i x hx => by
    refine ⟨fun h => mem_iUnion.2 ⟨i, h⟩, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (disjoint_left.1 (hd hji) (hes j (hA j hj)) hx).elim
  exact ⟨fun i => (Q i).isCompact_side.isClosed, hd, rfl, fun i => Set.ext fun x =>
    ⟨fun hx => ⟨(key (fun _ => subset_rfl) i x (hes i hx)).1 hx, hes i hx⟩,
      fun hx => (key (fun _ => subset_rfl) i x hx.2).2 hx.1⟩,
    iUnion_mono hes, fun i x hx => key (A := fun j => (Q j).sutures)
      (fun j y hy => hy.1) i x (hes i hx), fun i x hx => key (A := fun j => (Q j).filled)
      (fun j y hy => ((Q j).filled_subset hy).1) i x (hes i hx)⟩

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {P : Piece N} {φ : N → ℂ}

/-- The disc hypothesis moves along the rounding from taut children. -/
theorem outerDiscsClean_of_isTransport (hN : IsOrientableManifold 3 N) {ι : Type*} [Finite ι]
    {Q : ι → Piece N} {c ε : ℝ} {L L' : Set N} (hQ : ∀ i, (Q i).IsTaut)
    (hd : Pairwise (Disjoint on fun i => (Q i).side)) {f g : N → N}
    (h : Pattern.IsTransport
      ⟨⋃ i, (Q i).side, ⋃ i, (Q i).edge, ⋃ i, (Q i).sutures, ⋃ i, (Q i).filled⟩
      (P.cornerCut φ c ε false) L L' f g) :
    P.OuterDiscsClean φ c ε := by
  set p : Pattern N :=
    ⟨⋃ i, (Q i).side, ⋃ i, (Q i).edge, ⋃ i, (Q i).sutures, ⋃ i, (Q i).filled⟩
  have hsum := isSum_iUnion Q hd
  intro d hd' hm x hx hsub
  set q := P.cornerCut φ c ε false
  -- the disc comes from one piece
  have hsutq : q.sutures ∩ d '' closedBall 0 1 ⊆ q.edge := fun y ⟨_, w, hw, e⟩ => e ▸ (hm hw).1
  have hxd : x ∈ d '' closedBall 0 1 := hsub (mem_connectedComponentIn hx)
  have hxe : x ∈ q.edge := hsutq ⟨hx, hxd⟩
  have hside : MapsTo d (closedBall 0 1) q.side := fun w hw => h.edge_subset' (hm hw).1
  have hgd : IsDiscMap (g ∘ d) := ⟨h.continuousOn_inv.comp hd'.continuousOn hside,
    h.symm.leftInvOn.injOn.comp hd'.injOn hside⟩
  have hgm : MapsTo (g ∘ d) (closedBall 0 1) (p.edge \ p.filled) := fun w hw => by
    have he : g (d w) ∈ p.edge := (h.symm.mem_edge _ (hside hw)).2 (hm hw).1
    exact ⟨he, fun hF => (hm hw).2 ((h.symm.mem_filled _ (hm hw).1).1 hF)⟩
  obtain ⟨i, hi⟩ := hsum.exists_subset hgd.isPreconnected_image
    (fun y ⟨w, hw, e⟩ => e ▸ hsum.edge_subset (hgm hw).1)
    ⟨_, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩
  have hQm : MapsTo (g ∘ d) (closedBall 0 1) ((Q i).edge \ (Q i).filled) := fun w hw => by
    have he := hsum.mem_edge (hgm hw).1 (hi (mem_image_of_mem _ hw))
    exact ⟨he, fun hF => (hgm hw).2 ((hsum.mem_filled i _ he).1 hF)⟩
  set x' := g x
  have hx's : x' ∈ (Q i).side := by
    obtain ⟨w, hw, hwe⟩ := hxd
    exact hi ⟨w, hw, congrArg g hwe⟩
  have hx'e : x' ∈ p.edge := (h.symm.mem_edge _ (h.edge_subset' hxe)).2 hxe
  have hfx : f x' = x := h.rightInvOn (h.edge_subset' hxe)
  have hx'S : x' ∈ (Q i).sutures := (hsum.mem_sutures i _ (hsum.mem_edge hx'e hx's)).2
    ((h.symm.mem_sutures _ hxe).2 hx)
  have hSe : ∀ y ∈ p.sutures, y ∈ p.edge := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨j, hj.1⟩
  have hSsub : p.sutures ⊆ p.side := fun y hy => hsum.edge_subset (hSe y hy)
  have hQS : (Q i).sutures = p.sutures ∩ (Q i).side := Set.ext fun y =>
    ⟨fun hy => ⟨mem_iUnion.2 ⟨i, hy⟩, (show (Q i).height y = 0 from hy.1).ge⟩,
      fun hy => (hsum.mem_sutures i y (hsum.mem_edge (hSe y hy.1) hy.2)).2 hy.1⟩
  -- the edge of the piece is a sphere with one suture
  have hfS : f '' p.sutures ⊆ q.sutures := fun y ⟨z, hz, e⟩ =>
    e ▸ (h.mem_sutures z (hSe z hz)).2 hz
  obtain ⟨hconn, hfill, ⟨φ'⟩⟩ := (hQ i).suture_of_disc hN hgd hQm hx'S fun y hy => by
    rw [hQS] at hy
    have hy' := connectedComponentIn_mono x' inter_subset_left hy
    have hfy : f y ∈ connectedComponentIn q.sutures x := by
      rw [← hfx]
      exact connectedComponentIn_mono _ hfS
        ((h.continuousOn.mono hSsub).image_connectedComponentIn_subset
          (mem_iUnion.2 ⟨i, hx'S⟩) (mem_image_of_mem f hy'))
    obtain ⟨w, hw, hwe⟩ := hsub hfy
    exact ⟨w, hw, (congrArg g hwe).trans
      (h.leftInvOn (hSsub (connectedComponentIn_subset _ _ hy')))⟩
  have hEe : p.edge ⊆ p.side := hsum.edge_subset
  have hEi : connectedComponentIn p.edge x' = (Q i).edge := by
    rw [← hsum.connectedComponentIn_inter hEe hx'e hx's, ← hsum.edge_eq i]
    refine (connectedComponentIn_subset _ _).antisymm fun y hy => ?_
    refine IsPreconnected.subset_connectedComponentIn ?_ (hsum.mem_edge hx'e hx's) subset_rfl hy
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) 1)
    exact isPreconnected_iff_preconnectedSpace.2
      (φ'.symm.surjective.denseRange.preconnectedSpace φ'.symm.continuous)
  have hfE : f '' p.edge = q.edge := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (h.mem_edge y (hEe hy)).2 hy
    · exact ⟨g y, (h.symm.mem_edge _ (h.edge_subset' hy)).2 hy,
        h.rightInvOn (h.edge_subset' hy)⟩
  have hcompE : connectedComponentIn q.edge x = f '' (Q i).edge := by
    rw [← hEi, h.image_connectedComponentIn hEe hx'e, hfE, hfx]
  have hEisub : (Q i).edge ⊆ p.edge := fun y hy => mem_iUnion.2 ⟨i, hy⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hcompE]
    have := isCompact_iff_compactSpace.1 (Q i).isCompact_edge
    exact ⟨((Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f (Q i).edge
      (h.leftInvOn.injOn.mono (hEisub.trans hEe))) ((h.continuousOn.mono
        (hEisub.trans hEe)).domRestrict.subtype_mk _)).symm).trans φ'⟩
  · rw [hcompE]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, hys⟩
      have hyS : y ∈ (Q i).sutures :=
        (hsum.mem_sutures i y hy).2 ((h.mem_sutures y (hEisub hy)).1 hys)
      refine IsPreconnected.subset_connectedComponentIn
        (hconn.isPreconnected.image f
          (h.continuousOn.mono fun z hz => hEe (hEisub hz.1)))
        ⟨x', hx'S, hfx⟩ ?_ (mem_image_of_mem f hyS)
      rintro _ ⟨z, hz, rfl⟩
      exact hfS (mem_image_of_mem f (mem_iUnion.2 ⟨i, hz⟩))
    · intro y hy
      refine ⟨?_, connectedComponentIn_subset _ _ hy⟩
      rw [← hcompE]
      have hye : connectedComponentIn q.sutures x ⊆ q.edge := fun z hz =>
        hsutq ⟨connectedComponentIn_subset _ _ hz, hsub hz⟩
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hye hy
  · rw [hcompE, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyF
    have := (hsum.mem_filled i y hy).2 ((h.mem_filled y (hEisub hy)).1 hyF)
    exact (hfill ▸ this : y ∈ (∅ : Set N))

end Canon.Sutured.Piece
