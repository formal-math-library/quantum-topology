import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockRings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PlacedArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.StrandRoutes

/-!
# The picture of the rings, arc by arc

The picture of the rings is made of the legs, the arches, the meridians and the arcs of the
blocks.

## Main results

* `Canon.ChainMail.ringArc_blockArcEdge`: the part of a ring in a tetrahedron;
* `Canon.ChainMail.pictureRings_eq`: the picture of the rings, arc by arc.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
variable [Nontrivial V]

theorem isModelPoint_coreArc (t : T.Simplex 3) (n : Fin 6) {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) :
    IsModelPoint (coreArc (isPositive T t) n τ) := by
  obtain ⟨w, hw, e⟩ := (coreArc_image_Icc (isPositive T t) n).subset ⟨τ, h, rfl⟩
  exact e ▸ isModelPoint_blockMap _ (blockRing_subset_lowWeights t (blockArcEdge_lt _ n) hw)

/-- The part of a ring in a tetrahedron is the middle of an arc in its place and two routes. -/
theorem ringArc_blockArcEdge (t : T.Simplex 3) (n : Fin 6) :
    ringArc T t (blockArcEdge (isPositive T t) n).1 (blockArcEdge (isPositive T t) n).2 =
      placedArc T t n '' Icc (1 / 4) (3 / 4) ∪
        ((fun s => routePoint (blockRow T) (capRow T) (holeSide T t (blockArcEnds n).1.1) s
            (strandDisc (blockArcEnds n).1.2).1 (strandDisc (blockArcEnds n).1.2).2) '' Ioc 1 2 ∪
          (fun s => routePoint (blockRow T) (capRow T) (holeSide T t (blockArcEnds n).2.1) s
            (strandDisc (blockArcEnds n).2.2).1 (strandDisc (blockArcEnds n).2.2).2) ''
            Ioc 1 2) := by
  have mem : ∀ (k : Fin 4) (m : Fin 3) (s : ℝ), 1 ≤ s →
      axisPoint k s (strandDisc m).1 (strandDisc m).2 ∈ legRegion k := fun k m s hs => by
    simp only [legRegion, mem_ofPred_eq, axisCoord_axisPoint]
    exact ⟨hs, abs_strandDisc_fst_le m, (abs_strandDisc_le m).2.trans (by norm_num)⟩
  have core : ∀ τ ∈ Icc (1 / 4 : ℝ) (3 / 4), placeBlock (blockRow T) (capRow T) (tetPlace T)
      (holeSide T) t (coreArc (isPositive T t) n τ) = placedArc T t n τ := fun τ hτ =>
    placeBlock_of_mem_core (idxOf_holeSide (T := T)) t (coreArc_mem_coreRegion _ _ hτ)
      (isModelPoint_coreArc t n ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  rw [ringArc, ← coreArc_image_Icc]
  refine Subset.antisymm ?_ (union_subset ?_ (union_subset ?_ ?_))
  · rintro _ ⟨_, ⟨τ, ⟨h0, h1⟩, rfl⟩, rfl⟩
    rcases lt_or_ge τ (1 / 4) with h | h
    · rw [coreArc_start _ _ h.le, placeBlock_of_mem _ (mem _ _ _ (by linarith)),
        axisCoord_axisPoint]
      exact .inr (.inl ⟨2 - 4 * τ, ⟨by linarith, by linarith⟩, rfl⟩)
    rcases le_or_gt τ (3 / 4) with h' | h'
    · exact .inl ⟨τ, ⟨h, h'⟩, (core τ ⟨h, h'⟩).symm⟩
    · rw [coreArc_finish _ _ h'.le, placeBlock_of_mem _ (mem _ _ _ (by linarith)),
        axisCoord_axisPoint]
      exact .inr (.inr ⟨4 * τ - 2, ⟨by linarith, by linarith⟩, rfl⟩)
  · rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨_, ⟨τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩, core τ hτ⟩
  · rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨_, ⟨(2 - s) / 4, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [coreArc_start _ _ (by linarith), show 2 - 4 * ((2 - s) / 4) = s by ring,
      placeBlock_of_mem _ (mem _ _ _ hs₁.le), axisCoord_axisPoint]
  · rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨_, ⟨(2 + s) / 4, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [coreArc_finish _ _ (by linarith), show 4 * ((2 + s) / 4) - 2 = s by ring,
      placeBlock_of_mem _ (mem _ _ _ hs₁.le), axisCoord_axisPoint]

/-- The picture of the rings is made of the legs, the arches, the meridians and the arcs of the
blocks. -/
theorem pictureRings_eq :
    pictureRings T =
      (⋃ (x : T.Simplex 2 × Bool) (m : Fin 3),
          legStrand strandDisc (blockRow T) (capRow T) x m ''
            legInterval (blockRow T) (capRow T) x m) ∪
        (⋃ (c : T.Simplex 2) (m : Fin 3),
          archStrand strandDisc (capRow T) (c, true) m '' Ioo (-(3 / 2)) (3 / 2)) ∪
        (⋃ c : T.Simplex 2, range (pairMeridian (capRow T) ((capRow T).idxOf (c, true)))) ∪
        ⋃ (t : T.Simplex 3) (n : Fin 6), placedArc T t n '' Ioo (3 / 16) (13 / 16) := by
  set legs := ⋃ (x : T.Simplex 2 × Bool) (m : Fin 3),
    legStrand strandDisc (blockRow T) (capRow T) x m '' legInterval (blockRow T) (capRow T) x m
  set arches := ⋃ (c : T.Simplex 2) (m : Fin 3),
    archStrand strandDisc (capRow T) (c, true) m '' Ioo (-(3 / 2)) (3 / 2)
  set R := ⋃ (x : T.Simplex 2 × Bool) (m : Fin 3), (fun s => routePoint (blockRow T) (capRow T) x s
    (strandDisc m).1 (strandDisc m).2) '' Ioc 1 2
  set P := ⋃ (t : T.Simplex 3) (n : Fin 6), placedArc T t n '' Icc (1 / 4) (3 / 4)
  set cores := ⋃ (t : T.Simplex 3) (n : Fin 6), placedArc T t n '' Ioo (3 / 16) (13 / 16)
  have inL : ∀ x m, legStrand strandDisc (blockRow T) (capRow T) x m ''
      legInterval (blockRow T) (capRow T) x m ⊆ legs ∪ arches := fun x m _ h =>
    .inl (mem_iUnion₂.2 ⟨x, m, h⟩)
  have inA : ∀ c m,
      archStrand strandDisc (capRow T) (c, true) m '' Ioo (-(3 / 2)) (3 / 2) ⊆ legs ∪ arches :=
    fun c m _ h => .inr (mem_iUnion₂.2 ⟨c, m, h⟩)
  -- the routes are the legs and the arches
  have hR : R = legs ∪ arches := by
    refine Subset.antisymm (iUnion₂_subset fun x m => ?_) (union_subset
      (iUnion₂_subset fun x m => ?_) (iUnion₂_subset fun c m => ?_))
    · obtain ⟨c, _ | _⟩ := x
      · have h := (subset_union_right.trans (image_route_pair c m.rev).subset)
        rw [Fin.rev_rev] at h
        refine h.trans (union_subset (union_subset ?_ ?_) ?_)
        · exact inL (c, true) m.rev
        · exact inL (c, false) m
        · exact inA c m.rev
      · refine (subset_union_left.trans (image_route_pair c m).subset).trans
          (union_subset (union_subset ?_ ?_) ?_)
        · exact inL (c, true) m
        · exact inL (c, false) m.rev
        · exact inA c m
    · obtain ⟨c, _ | _⟩ := x
      · have h := (subset_union_right.trans subset_union_left).trans
          (image_route_pair c m.rev).superset
        rw [Fin.rev_rev] at h
        exact h.trans (union_subset (fun _ hp => mem_iUnion₂.2 ⟨(c, true), m.rev, hp⟩)
          (fun _ hp => mem_iUnion₂.2 ⟨(c, false), m, hp⟩))
      · exact ((subset_union_left.trans subset_union_left).trans
          (image_route_pair c m).superset).trans (union_subset
          (fun _ hp => mem_iUnion₂.2 ⟨(c, true), m, hp⟩)
          (fun _ hp => mem_iUnion₂.2 ⟨(c, false), m.rev, hp⟩))
    · exact (subset_union_right.trans (image_route_pair c m).superset).trans (union_subset
        (fun _ hp => mem_iUnion₂.2 ⟨(c, true), m, hp⟩)
        (fun _ hp => mem_iUnion₂.2 ⟨(c, false), m.rev, hp⟩))
  -- the pictures of the rings of the edges
  have hE : (⋃ e : T.Simplex 1, pictureMap T '' {x | x.1 ∈ edgeRing T e}) = P ∪ R := by
    refine Subset.antisymm (iUnion_subset fun e => ?_) (union_subset
      (iUnion₂_subset fun t n => ?_) (iUnion₂_subset fun x m => ?_))
    · rw [pictureMap_image_edgeRing]
      simp only [iUnion_subset_iff]
      intro t i j hij _
      obtain ⟨n, hn⟩ := exists_blockArcEdge (isPositive T t) hij
      have := ringArc_blockArcEdge t n
      rw [hn] at this
      rw [this]
      exact union_subset_union (fun _ hp => mem_iUnion₂.2 ⟨t, n, hp⟩) (union_subset
        (fun _ hp => mem_iUnion₂.2 ⟨_, _, hp⟩) (fun _ hp => mem_iUnion₂.2 ⟨_, _, hp⟩))
    all_goals
      have sub : ∀ t n, ringArc T t (blockArcEdge (isPositive T t) n).1
          (blockArcEdge (isPositive T t) n).2 ⊆
          ⋃ e : T.Simplex 1, pictureMap T '' {x | x.1 ∈ edgeRing T e} := fun t n =>
        subset_iUnion_of_subset (t.edge _ _ (blockArcEdge_lt _ n)) (by
          rw [pictureMap_image_edgeRing]
          exact subset_iUnion₂_of_subset t _ (subset_iUnion₂_of_subset _ (blockArcEdge_lt _ n)
            (subset_iUnion_of_subset rfl Subset.rfl)))
    · exact (subset_union_left.trans (ringArc_blockArcEdge t n).superset).trans (sub t n)
    · obtain ⟨t, k, rfl⟩ := exists_holeSide_eq x (mem_blockRow x)
      obtain ⟨n, hn | hn, -⟩ := existsUnique_blockArcEnds k m
      · have h := (subset_union_left.trans subset_union_right).trans
          (ringArc_blockArcEdge t n).superset
        rw [hn] at h
        exact h.trans (sub t n)
      · have h := (subset_union_right.trans subset_union_right).trans
          (ringArc_blockArcEdge t n).superset
        rw [hn] at h
        exact h.trans (sub t n)
  -- the ends of the arcs are on the legs
  have hC : P ⊆ cores ∧ cores ⊆ P ∪ legs := by
    refine ⟨iUnion₂_mono fun t n => image_mono (Icc_subset_Ioo (by norm_num) (by norm_num)),
      iUnion₂_subset fun t n => image_subset_iff.2 fun τ hτ => ?_⟩
    rcases lt_or_ge τ (1 / 4) with h | h
    · rw [mem_preimage, placedArc_left t n (by linarith [hτ.1]) h.le]
      exact .inr (mem_iUnion₂.2 ⟨_, _, _,
        legHeight_mem_legInterval t _ _ (by linarith) (by linarith [hτ.1]), rfl⟩)
    rcases le_or_gt τ (3 / 4) with h' | h'
    · exact .inl (mem_iUnion₂.2 ⟨t, n, τ, ⟨h, h'⟩, rfl⟩)
    · rw [mem_preimage, placedArc_right t n h'.le (by linarith [hτ.2])]
      exact .inr (mem_iUnion₂.2 ⟨_, _, _,
        legHeight_mem_legInterval t _ _ (by linarith) (by linarith [hτ.2]), rfl⟩)
  rw [pictureRings, iUnion_sum]
  simp only [ring, Sum.elim_inl, Sum.elim_inr, pictureMap_image_triangleRing, hE, hR]
  refine Subset.antisymm (union_subset (union_subset ?_ ?_) ?_) (union_subset
    (union_subset (union_subset ?_ ?_) ?_) ?_)
  · exact hC.1.trans subset_union_right
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  · exact subset_union_left.trans (subset_union_right.trans subset_union_left)
  · exact subset_union_right.trans (subset_union_right.trans subset_union_left)
  · exact subset_union_right
  · exact hC.2.trans (union_subset (subset_union_left.trans subset_union_left)
      (subset_union_left.trans (subset_union_right.trans subset_union_left)))

end Canon.ChainMail

end
