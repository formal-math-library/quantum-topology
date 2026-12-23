import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Gaps
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Twisted stages

A plain stage is twisted if one of its gaps returns to one component of the next edge.  The
parities of the numbers of returning gaps on the segments of the mesh are independent over the
twisted stages: if a sum of them is even on every segment, the parity of the gaps before a point
of a next edge does not depend on the end it is counted from and is constant along partners,
hence along the component, but a gap changes it.  So there are no more twisted stages than
segments in the mesh.

## Main results

* `Canon.Chartwise.IsNestedStages.reflTransGen_of_mem_connectedComponentIn`: the points of one
  component of an edge on the segments of the mesh are linked by partners.
* `NormalSurfaces.TorusFiniteness.ncard_twisted_le`
-/

noncomputable section

open Set Metric Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise.IsNestedStages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {K : SimplicialComplex ℝ E} {φ : E → N}
  {h : ℕ → N → ℝ} {n k : ℕ} {a b : E}

/-- The points of one component of an edge on the segments of the mesh are linked by partners. -/
theorem reflTransGen_of_mem_connectedComponentIn (hc : IsNestedStages O h n)
    (hm : IsMeshed K φ h n) (hKO : φ '' K.space ⊆ O) (hD : HasDiscPieces K (fun i => h i ∘ φ) n)
    (hk : k ∈ Finset.Icc 1 n)
    (ha : ∃ t ∈ K.faces, t.card = 2 ∧ a ∈ convexHull ℝ (t : Set E))
    (hb : ∃ t ∈ K.faces, t.card = 2 ∧ b ∈ convexHull ℝ (t : Set E))
    (ha0 : h k (φ a) = 0) (hab : φ b ∈ connectedComponentIn {x | h k x = 0} (φ a)) :
    Relation.ReflTransGen
      (fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ ArePartners (fun i => h i ∘ φ) k s x y) a b := by
  set R := fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ ArePartners (fun i => h i ∘ φ) k s x y
  set Z := {z : E | h k (φ z) = 0}
  let IsEdgePoint := fun z => ∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E)
  have hkn := (Finset.mem_Icc.1 hk).2
  have hf := hm.isTransverseTo k hk
  have hd := hc.isSmoothNear hm hkn
  have haK : a ∈ K.space :=
    let ⟨_, ht, _, hat⟩ := ha; K.convexHull_subset_space ht hat
  have hbK : b ∈ K.space :=
    let ⟨_, ht, _, hbt⟩ := hb; K.convexHull_subset_space ht hbt
  set π := Function.invFunOn φ K.space
  have hπ : ∀ z ∈ K.space, π (φ z) = z := hm.isMesh.injOn.leftInvOn_invFunOn
  set C := connectedComponentIn {x : N | h k x = 0} (φ a)
  have hCint : C ⊆ interior (φ '' K.space) := fun x hx =>
    hc.subset_interior hm hkn
      (show h k x = 0 from connectedComponentIn_subset {x : N | h k x = 0} (φ a) hx).ge
  set M := π '' C
  have hM : IsPreconnected M :=
    isPreconnected_connectedComponentIn.image π
      ((Canon.continuousOn_invFunOn hm.isMesh.isSmoothComplex.isCompact_space
        hm.isMesh.isSmoothComplex.continuousOn hm.isMesh.injOn).mono
          (hCint.trans interior_subset))
  have haM : a ∈ M := ⟨φ a, mem_connectedComponentIn ha0, hπ a haK⟩
  have hbM : b ∈ M := ⟨φ b, hab, hπ b hbK⟩
  -- the pieces through the points on the segments
  let W : Finset E → Set E := fun T => Z ∩ convexHull ℝ (T : Set E)
  let A : Set (Set E) := ⋃ T ∈ {T ∈ K.faces | T.card = 4},
    connectedComponentIn (W T) '' {z ∈ W T | IsEdgePoint z}
  have hA : A.Finite := by
    refine (hm.finite.sep _).biUnion fun T _ => ?_
    refine Set.Finite.image _ (((hm.finite.sep fun t => t.card = 2).biUnion fun t ht =>
      hf.finite_edge hd ht.1 ht.2).subset ?_)
    rintro z ⟨hz, t, ht, ht2, hzt⟩
    exact mem_biUnion (show t ∈ {t ∈ K.faces | t.card = 2} from ⟨ht, ht2⟩) ⟨hz.1, hzt⟩
  have hAc : ∀ D ∈ A, IsClosed D := by
    intro D hDA
    obtain ⟨T, ⟨hT, -⟩, y, ⟨hy, -⟩, rfl⟩ := mem_iUnion₂.1 hDA
    refine closure_subset_iff_isClosed.1 ((isPreconnected_connectedComponentIn.closure
      ).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy))
      (closure_minimal (connectedComponentIn_subset _ _) ?_))
    show IsClosed (Z ∩ convexHull ℝ (T : Set E))
    rw [inter_comm]
    exact (hd.continuousOn.mono (K.convexHull_subset_space hT)).preimage_isClosed_of_isClosed
      (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isClosed_singleton
  have hpiece : ∀ T ∈ K.faces, T.card = 4 → ∀ z ∈ W T, ∃ D ∈ A, z ∈ D := fun T hT h4 z hz => by
    obtain ⟨w, hw, p, hp, q, hq, hpq, hwpq⟩ := hc.exists_mem_edge_tetrahedron hKO hm hD hk hT h4 hz
    refine ⟨_, mem_iUnion₂.2 ⟨T, ⟨hT, h4⟩, w, ⟨connectedComponentIn_subset _ _ hw, {p, q},
      K.down_closed hT (by simp [Finset.insert_subset_iff, hp, hq]) (by simp),
      Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩, rfl⟩, ?_⟩
    exact (connectedComponentIn_eq hw).le (mem_connectedComponentIn hz)
  have hcover : M ⊆ ⋃ D ∈ A, D := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨T, hT, h4, z, hz, rfl⟩ :=
      hm.isMesh.isSmoothComplex.exists_mem_tetrahedron (hCint hx)
    rw [hπ z (K.convexHull_subset_space hT hz)]
    obtain ⟨D, hDA, hzD⟩ := hpiece T hT h4 z
      ⟨connectedComponentIn_subset {x : N | h k x = 0} (φ a) hx, hz⟩
    exact mem_biUnion hDA hzD
  -- linkage passes through a piece and its meetings with others
  have hlink : ∀ D ∈ A, ∀ w ∈ D, ∀ z ∈ D, IsEdgePoint w → IsEdgePoint z →
      Relation.ReflTransGen R a w → Relation.ReflTransGen R a z := by
    intro D hDA w hw z hz hwe hze hr
    obtain ⟨T, ⟨hT, h4⟩, y, -, rfl⟩ := mem_iUnion₂.1 hDA
    exact hr.trans (Relation.ReflTransGen.mono (fun x x' ⟨s, hs, h3, _, hp⟩ => ⟨s, hs, h3, hp⟩) _ _
      (hc.reflTransGen_arePartners hm hD hk hT h4 hwe hze ((connectedComponentIn_eq hw).le hz)))
  let Good := fun D : Set E => ∃ z ∈ D, IsEdgePoint z ∧ Relation.ReflTransGen R a z
  have hmeet : ∀ D ∈ A, ∀ D' ∈ A, (M ∩ (D ∩ D')).Nonempty → Good D → Good D' := by
    rintro D hDA D' hDA' ⟨z, -, hzD, hzD'⟩ hg
    obtain ⟨T, ⟨hT, h4⟩, y, -, rfl⟩ := mem_iUnion₂.1 hDA
    obtain ⟨T', ⟨hT', h4'⟩, y', -, rfl⟩ := mem_iUnion₂.1 hDA'
    obtain ⟨hzZ, hzT⟩ := connectedComponentIn_subset _ _ hzD
    have hzT' := (connectedComponentIn_subset _ _ hzD').2
    rcases eq_or_ne T T' with rfl | hTT
    · rwa [← (connectedComponentIn_eq hzD).trans (connectedComponentIn_eq hzD').symm]
    have hzs := K.inter_subset_convexHull hT hT' ⟨hzT, hzT'⟩
    rw [← Finset.coe_inter] at hzs
    set s := T ∩ T' with hs
    have hsne : s.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨z, hzs⟩
    have hsK : s ∈ K.faces := K.down_closed hT Finset.inter_subset_left hsne
    have hs4 : s.card < 4 := h4 ▸ Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e => hTT
        (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 e) (by omega))⟩)
    -- a point of both pieces on a segment
    obtain ⟨v, hvD, hvD', hve⟩ : ∃ v ∈ connectedComponentIn (W T) y,
        v ∈ connectedComponentIn (W T') y' ∧ IsEdgePoint v := by
      have hpos := Finset.card_pos.2 hsne
      obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
        rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzs
        subst hzs
        exact absurd hzZ (hf.apply_vertex_ne_zero (hv ▸ hsK))
      · exact ⟨z, hzD, hzD', s, hsK, h2, hzs⟩
      · obtain ⟨v, hv, p, hp, q, hq, hpq, hvpq⟩ :=
          hc.exists_mem_edge hKO hm hD hk hsK h3 (x := z) ⟨hzZ, hzs⟩
        refine ⟨v, (connectedComponentIn_eq hzD).ge (connectedComponentIn_mono _
            (inter_subset_inter_right _ (convexHull_mono
              (Finset.coe_subset.2 Finset.inter_subset_left))) hv),
          (connectedComponentIn_eq hzD').ge (connectedComponentIn_mono _
            (inter_subset_inter_right _ (convexHull_mono
              (Finset.coe_subset.2 Finset.inter_subset_right))) hv), {p, q},
          K.down_closed hsK (by simp [Finset.insert_subset_iff, hp, hq]) (by simp),
          Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩
    obtain ⟨w, hw, hwe, hwr⟩ := hg
    exact ⟨v, hvD', hve, hlink _ hDA w hw v hvD hwe hve hwr⟩
  obtain ⟨Da, hDa, haD⟩ := mem_iUnion₂.1 (hcover haM)
  obtain ⟨Db, hDb, hbD⟩ := mem_iUnion₂.1 (hcover hbM)
  have hchain := KneserMilnor.reflTransGen_of_isPreconnected hM hA (F := fun D : Set E => D) hAc
    hcover (R := fun D D' => Good D → Good D') hmeet hDa hDb ⟨a, haM, haD⟩ ⟨b, hbM, hbD⟩
  obtain ⟨w, hw, hwe, hwr⟩ : Good Db := by
    clear hDb hbD
    induction hchain with
    | refl => exact ⟨a, haD, ha, .refl⟩
    | tail _ hstep ih => exact hstep ih
  exact hlink Db hDb w hw b hbD hwe hb hwr

end Canon.Chartwise.IsNestedStages

namespace NormalSurfaces.TorusFiniteness

open Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {n i : ℕ}
  {p q r u v x y : E} {J : Finset ℕ}

omit [DecidableEq E] in
/-- Seen from the other end of a segment the coordinate order is reversed. -/
private theorem lineMap_mem_segment_right_iff (hpq : p ≠ q) {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) :
    AffineMap.lineMap p q s ∈ segment ℝ q (AffineMap.lineMap p q t) ↔ t ≤ s := by
  rw [← AffineMap.lineMap_apply_one_sub q p s, ← AffineMap.lineMap_apply_one_sub q p t,
    lineMap_mem_segment_iff hpq.symm (sub_nonneg.2 hs) (sub_nonneg.2 ht), sub_le_sub_iff_left]

/-- The gaps of the stages in `J` that return to the next edge and lie in `S`, as pairs of
ends. -/
private def returningGaps (K : SimplicialComplex ℝ E) (φ : E → N) (h : ℕ → N → ℝ) (J : Finset ℕ)
    (S : Set E) : Set (Finset E) :=
  {t | ∃ j ∈ J, ∃ a b, t = {a, b} ∧ IsStageGap K (fun m => h m ∘ φ) j a b ∧
    h (j + 1) (φ a) = 0 ∧ h (j + 1) (φ b) = 0 ∧ a ∈ S ∧ b ∈ S}

/-- The parity of the returning gaps of the stages in `J` in `S`. -/
private def gapParity (K : SimplicialComplex ℝ E) (φ : E → N) (h : ℕ → N → ℝ) (J : Finset ℕ)
    (S : Set E) : ZMod 2 :=
  (returningGaps K φ h J S).ncard

private theorem finite_returningGaps (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2)
    {S : Set E} (hS : S ⊆ convexHull ℝ (s : Set E)) : (returningGaps K φ h J S).Finite := by
  have hfin : (⋃ j ∈ J, {z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (s : Set E)).Finite :=
    J.finite_toSet.biUnion fun j hj =>
      (hm.isTransverseTo (j + 1) (Finset.mem_Icc.2 ⟨by omega, (hJ j hj).2⟩)).finite_edge
        (hc.isSmoothNear hm (hJ j hj).2) hs h2
  refine hfin.toFinset.powerset.finite_toSet.subset ?_
  rintro t ⟨j, hj, a, b, rfl, -, ha, hb, haS, hbS⟩
  simp only [Finset.mem_coe, Finset.mem_powerset, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finite.mem_toFinset, mem_iUnion₂]
  exact ⟨⟨j, hj, ha, hS haS⟩, j, hj, hb, hS hbS⟩

/-- Gaps of different stages are different, so the parities add up. -/
private theorem gapParity_eq_sum (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2) :
    gapParity K φ h J (convexHull ℝ (s : Set E)) =
      ∑ j ∈ J, gapParity K φ h {j} (convexHull ℝ (s : Set E)) := by
  induction J using Finset.induction_on with
  | empty => simp [gapParity, returningGaps]
  | @insert j J hjJ ih =>
    simp only [Finset.forall_mem_insert] at hJ
    rw [Finset.sum_insert hjJ, ← ih hJ.2, gapParity, gapParity, gapParity, ← Nat.cast_add,
      ← Set.ncard_union_eq ?_ (finite_returningGaps hc hm (by simpa using hJ.1) hs h2 subset_rfl)
        (finite_returningGaps hc hm hJ.2 hs h2 subset_rfl)]
    · refine congrArg (fun G : Set (Finset E) => (G.ncard : ZMod 2)) (Set.ext fun t => ?_)
      simp only [returningGaps, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left,
        mem_union, mem_ofPred_eq]
    · refine disjoint_left.2 ?_
      rintro t ⟨j', hj', a, b, rfl, -, ha, -⟩ ⟨k, hk, c, d, hcd, -, hc0, hd0, -⟩
      obtain rfl := Finset.mem_singleton.1 hj'
      have hac : a = c ∨ a = d := by
        have : a ∈ ({c, d} : Finset E) := hcd ▸ Finset.mem_insert_self a {b}
        simpa using this
      have ha' : h (k + 1) (φ a) = 0 := hac.elim (· ▸ hc0) (· ▸ hd0)
      exact hjJ (by
        have := hc.index_eq hJ.1.2 (hJ.2 k hk).2 ha ha'
        rwa [show j' = k by omega])

/-- The gaps on a segment lie on one or the other side of a point of an edge. -/
private theorem gapParity_add (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) (hi : i ≤ n) (hpq : p ≠ q) (hpqK : {p, q} ∈ K.faces)
    (hx : x ∈ segment ℝ p q) (hx0 : h i (φ x) = 0) :
    gapParity K φ h J (segment ℝ p x) + gapParity K φ h J (segment ℝ q x) =
      gapParity K φ h J (segment ℝ p q) := by
  have hhull : segment ℝ p q ⊆ convexHull ℝ (({p, q} : Finset E) : Set E) := by simp
  have hpx := (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hx
  have hqx := (convex_segment p q).segment_subset (right_mem_segment ℝ p q) hx
  rw [gapParity, gapParity, gapParity, ← Nat.cast_add, ← Set.ncard_union_eq ?_
    (finite_returningGaps hc hm hJ hpqK (Finset.card_pair hpq) (hpx.trans hhull))
    (finite_returningGaps hc hm hJ hpqK (Finset.card_pair hpq) (hqx.trans hhull))]
  · refine congrArg (fun G : Set (Finset E) => (G.ncard : ZMod 2)) (Set.ext fun t => ?_)
    refine ⟨?_, ?_⟩
    · rintro (⟨j, hj, a, b, rfl, hg, ha, hb, haS, hbS⟩ | ⟨j, hj, a, b, rfl, hg, ha, hb, haS, hbS⟩)
      exacts [⟨j, hj, a, b, rfl, hg, ha, hb, hpx haS, hpx hbS⟩,
        ⟨j, hj, a, b, rfl, hg, ha, hb, hqx haS, hqx hbS⟩]
    rintro ⟨j, hj, a, b, rfl, hg, ha, hb, haS, hbS⟩
    obtain ⟨w, hw, rfl⟩ := exists_lineMap_eq hx
    obtain ⟨s, hs, rfl⟩ := exists_lineMap_eq haS
    obtain ⟨t, ht, rfl⟩ := exists_lineMap_eq hbS
    have hno : ∀ {c d : ℝ}, c < w → w < d →
        IsStageGap K (fun m => h m ∘ φ) j (AffineMap.lineMap p q c) (AffineMap.lineMap p q d) →
        False := fun hcw hwd hg' => hc.apply_gap_ne_zero hg' (hJ j hj).2 hi
          (openSegment_lineMap p q (hcw.trans hwd) ▸ mem_image_of_mem _ ⟨hcw, hwd⟩) hx0
    have : s ≤ w ∧ t ≤ w ∨ w ≤ s ∧ w ≤ t := by
      rcases le_or_gt s w with h1 | h1 <;> rcases le_or_gt t w with h2 | h2
      · exact .inl ⟨h1, h2⟩
      · rcases h1.lt_or_eq with h1 | h1
        exacts [(hno h1 h2 hg).elim, .inr ⟨h1.ge, h2.le⟩]
      · rcases h2.lt_or_eq with h2 | h2
        exacts [(hno h2 h1 hg.symm).elim, .inr ⟨h1.le, h2.ge⟩]
      · exact .inr ⟨h1.le, h2.le⟩
    rcases this with h' | h'
    · exact .inl ⟨j, hj, _, _, rfl, hg, ha, hb, (lineMap_mem_segment_iff hpq hs.1 hw.1).2 h'.1,
        (lineMap_mem_segment_iff hpq ht.1 hw.1).2 h'.2⟩
    · exact .inr ⟨j, hj, _, _, rfl, hg, ha, hb,
        (lineMap_mem_segment_right_iff hpq hs.2 hw.2).2 h'.1,
        (lineMap_mem_segment_right_iff hpq ht.2 hw.2).2 h'.2⟩
  · refine disjoint_left.2 ?_
    rintro t ⟨j, hj, a, b, rfl, hg, -, -, haS, hbS⟩ ⟨k, hk, c, d, hcd, -, -, -, hcS, hdS⟩
    have hmem : ∀ z ∈ ({a, b} : Finset E), z = x := fun z hz => by
      have hz' : z ∈ segment ℝ q x := by
        rw [hcd] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        exact hz.elim (· ▸ hcS) (· ▸ hdS)
      have hz₁ : z ∈ segment ℝ p x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        exact hz.elim (· ▸ haS) (· ▸ hbS)
      obtain ⟨w, hw, rfl⟩ := exists_lineMap_eq hx
      obtain ⟨s, hs, rfl⟩ := exists_lineMap_eq (hpx hz₁)
      rw [lineMap_mem_segment_iff hpq hs.1 hw.1] at hz₁
      rw [lineMap_mem_segment_right_iff hpq hs.2 hw.2] at hz'
      rw [le_antisymm hz₁ hz']
    exact hg.2.1 ((hmem a (by simp)).trans (hmem b (by simp)).symm)

/-- With an even number of gaps on the segment, the parity before a point of an edge does not
depend on the end it is counted from. -/
private theorem gapParity_congr (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n)
    (heven : ∀ s ∈ K.faces, s.card = 2 → gapParity K φ h J (convexHull ℝ (s : Set E)) = 0)
    (hi : i ∈ Finset.Icc 1 n) (hpq : p ≠ q) (hpqK : {p, q} ∈ K.faces) (huv : u ≠ v)
    (huvK : {u, v} ∈ K.faces) (hx : x ∈ segment ℝ p q) (hx' : x ∈ segment ℝ u v)
    (hx0 : h i (φ x) = 0) :
    gapParity K φ h J (segment ℝ p x) = gapParity K φ h J (segment ℝ u x) := by
  have he := (hm.isTransverseTo i hi).pair_eq hpqK hpq huvK huv hx hx' hx0
  have hu : u = p ∨ u = q := by
    have : u ∈ ({p, q} : Finset E) := he.symm ▸ Finset.mem_insert_self u {v}
    simpa using this
  rcases hu with rfl | rfl
  · rfl
  · have h0 := heven _ hpqK (Finset.card_pair hpq)
    rw [Finset.coe_pair, convexHull_pair,
      ← gapParity_add hc hm hJ (Finset.mem_Icc.1 hi).2 hpq hpqK hx hx0] at h0
    exact CharTwo.add_eq_zero.1 h0

variable [FiniteDimensional ℝ E]

/-- The partners of the gaps before a point at a corner are gaps before its partner. -/
private theorem ncard_returningGaps_le (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun m => h m ∘ φ) n) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n)
    (hplain : ∀ j ∈ J, IsPlainStage K (fun m => h m ∘ φ) j) (hi : i ∈ Finset.Icc 1 n)
    (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p r)
    (hxy : ArePartners (fun m => h m ∘ φ) i {p, q, r} x y) :
    (returningGaps K φ h J (segment ℝ p x)).ncard ≤
      (returningGaps K φ h J (segment ℝ p y)).ncard := by
  have h3 : ({p, q, r} : Finset E).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hpqK : {p, q} ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff]) (by simp)
  have hprK : {p, r} ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff]) (by simp)
  have hpx := (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hx
  set P := fun z z' => ∃ m ∈ Finset.Icc 1 n, ArePartners (fun m => h m ∘ φ) m {p, q, r} z z'
  have hex : ∀ m ∈ Finset.Icc 1 n, ∀ z ∈ segment ℝ p x, h m (φ z) = 0 → ∃ z', P z z' :=
    fun m hmI z hz hz0 =>
      (hc.existsUnique_partner hm hmI hs h3 (by simp) (by simp) hpq ⟨hz0, hpx hz⟩).exists.imp
        fun z' h' => ⟨m, hmI, h'⟩
  classical
  let g : E → E := fun z => if hz : ∃ z', P z z' then hz.choose else z
  have hg : ∀ m ∈ Finset.Icc 1 n, ∀ z ∈ segment ℝ p x, h m (φ z) = 0 →
      ArePartners (fun m => h m ∘ φ) m {p, q, r} z (g z) ∧ g z ∈ segment ℝ p y := by
    intro m hmI z hz hz0
    have hP : ∃ z', P z z' := hex m hmI z hz hz0
    obtain ⟨m', hm', hzg⟩ : P z (g z) := by
      simp only [g, dif_pos hP]
      exact hP.choose_spec
    obtain rfl : m' = m :=
      hc.index_eq (Finset.mem_Icc.1 hm').2 (Finset.mem_Icc.1 hmI).2 hzg.eq_zero.1 hz0
    refine ⟨hzg, ?_⟩
    rcases eq_or_ne z x with rfl | hne
    · obtain rfl : i = m' :=
        hc.index_eq (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hm').2 hxy.eq_zero.1 hz0
      rw [(hc.existsUnique_partner hm hi hs h3 (by simp) (by simp) hpq ⟨hz0, hx⟩).unique hzg hxy]
      exact right_mem_segment ℝ p y
    · exact (hc.partner_between hm hN hm' hi hs hpq hpr hqr hx hz hne hzg hxy hy).2.1
  refine Set.ncard_le_ncard_of_injOn (Finset.image g) ?_ ?_
    (finite_returningGaps hc hm hJ hprK (Finset.card_pair hpr) (by
      rw [Finset.coe_pair, convexHull_pair]
      exact (convex_segment p r).segment_subset (left_mem_segment ℝ p r) hy))
  · rintro t ⟨j, hj, a, b, rfl, hab, ha, hb, haS, hbS⟩
    have hjI : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, (hJ j hj).2⟩
    obtain ⟨hga, hgaS⟩ := hg _ hjI a haS ha
    obtain ⟨hgb, hgbS⟩ := hg _ hjI b hbS hb
    exact ⟨j, hj, g a, g b, by rw [Finset.image_insert, Finset.image_singleton],
      (hplain j hj).2 _ hs h3 a b hab (j + 1) (j + 1) _ _ (.inr rfl) (.inr rfl) hga hgb,
      hga.eq_zero.2, hgb.eq_zero.2, hgaS, hgbS⟩
  · -- the partner determines the point
    have hinj : ∀ t ∈ returningGaps K φ h J (segment ℝ p x), ∀ z ∈ t,
        ∀ t' ∈ returningGaps K φ h J (segment ℝ p x), ∀ z' ∈ t', g z = g z' → z = z' := by
      have hpt : ∀ t ∈ returningGaps K φ h J (segment ℝ p x), ∀ z ∈ t,
          ∃ m ∈ Finset.Icc 1 n, z ∈ segment ℝ p x ∧ h m (φ z) = 0 := by
        rintro _ ⟨j, hj, a, b, rfl, -, ha, hb, haS, hbS⟩ z hz
        refine ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, (hJ j hj).2⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [⟨haS, ha⟩, ⟨hbS, hb⟩]
      intro t ht z hz t' ht' z' hz' he
      obtain ⟨m, hmI, hzS, hz0⟩ := hpt t ht z hz
      obtain ⟨m', hm'I, hzS', hz0'⟩ := hpt t' ht' z' hz'
      obtain ⟨hzg, -⟩ := hg m hmI z hzS hz0
      obtain ⟨hzg', -⟩ := hg m' hm'I z' hzS' hz0'
      rw [← he] at hzg'
      obtain rfl : m = m' := hc.index_eq (Finset.mem_Icc.1 hmI).2 (Finset.mem_Icc.1 hm'I).2
        hzg.eq_zero.2 hzg'.eq_zero.2
      obtain ⟨c, hcs, d, hds, hcd, hgcd⟩ := hzg.2.2.2
      exact (hc.existsUnique_partner hm hmI hs h3 hcs hds hcd ⟨hzg.eq_zero.2, hgcd⟩).unique
        hzg.symm hzg'.symm
    intro t ht t' ht' he
    refine Finset.Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g hz)
      exact hinj t' ht' z' hz' t ht z hz e ▸ hz'
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem g hz)
      exact hinj t ht z' hz' t' ht' z hz e ▸ hz'

/-- Across a corner the parity is the same at partners. -/
private theorem gapParity_partner (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun m => h m ∘ φ) n) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n)
    (hplain : ∀ j ∈ J, IsPlainStage K (fun m => h m ∘ φ) j) (hi : i ∈ Finset.Icc 1 n)
    (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p r)
    (hxy : ArePartners (fun m => h m ∘ φ) i {p, q, r} x y) :
    gapParity K φ h J (segment ℝ p x) = gapParity K φ h J (segment ℝ p y) := by
  have he : ({p, r, q} : Finset E) = {p, q, r} := by rw [Finset.pair_comm r q]
  rw [gapParity, gapParity, le_antisymm
    (ncard_returningGaps_le hc hm hN hJ hplain hi hs hpq hpr hqr hx hy hxy)
    (ncard_returningGaps_le hc hm hN hJ hplain hi (he.symm ▸ hs) hpr hpq hqr.symm hy hx
      (he.symm ▸ hxy.symm))]

omit [FiniteDimensional ℝ E] in
/-- A gap changes the parity. -/
private theorem gapParity_gap (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) (hiJ : i ∈ J)
    (hplain : IsPlainStage K (fun m => h m ∘ φ) i) (hpq : p ≠ q) (hpqK : {p, q} ∈ K.faces)
    {a b : E} (hg : IsStageGap K (fun m => h m ∘ φ) i a b) (ha0 : h (i + 1) (φ a) = 0)
    (hb0 : h (i + 1) (φ b) = 0) (ha : a ∈ segment ℝ p q) (hb : b ∈ segment ℝ p q)
    (hab : a ∈ segment ℝ p b) :
    gapParity K φ h J (segment ℝ p b) = gapParity K φ h J (segment ℝ p a) + 1 := by
  have hin : i + 1 ≤ n := (hJ i hiJ).2
  obtain ⟨u, hu, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨v, hv, rfl⟩ := exists_lineMap_eq hb
  rw [lineMap_mem_segment_iff hpq hu.1 hv.1] at hab
  have huv : u < v := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hsub : segment ℝ p (AffineMap.lineMap p q u) ⊆ segment ℝ p (AffineMap.lineMap p q v) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
      ((lineMap_mem_segment_iff hpq hu.1 hv.1).2 hab)
  have hhull : segment ℝ p (AffineMap.lineMap p q u) ⊆
      convexHull ℝ (({p, q} : Finset E) : Set E) := by
    rw [Finset.coe_pair, convexHull_pair]
    exact (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha
  rw [gapParity, gapParity, show returningGaps K φ h J (segment ℝ p (AffineMap.lineMap p q v)) =
      insert {AffineMap.lineMap p q u, AffineMap.lineMap p q v}
        (returningGaps K φ h J (segment ℝ p (AffineMap.lineMap p q u))) from ?_,
    Set.ncard_insert_of_notMem ?_
      (finite_returningGaps hc hm hJ hpqK (Finset.card_pair hpq) hhull), Nat.cast_succ]
  · rintro ⟨j, -, c, d, hcd, -, -, -, hcS, hdS⟩
    have hmem : AffineMap.lineMap p q v ∈ ({c, d} : Finset E) := hcd ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact huv.not_ge ((lineMap_mem_segment_iff hpq hv.1 hu.1).1
      (hmem.elim (fun e => e ▸ hcS) fun e => e ▸ hdS))
  ext t
  constructor
  swap
  · rintro (rfl | ⟨j, hj, c, d, rfl, hg', hc0, hd0, hcS, hdS⟩)
    · exact ⟨i, hiJ, _, _, rfl, hg, ha0, hb0,
        (lineMap_mem_segment_iff hpq hu.1 hv.1).2 hab, right_mem_segment ℝ p _⟩
    · exact ⟨j, hj, c, d, rfl, hg', hc0, hd0, hsub hcS, hsub hdS⟩
  rintro ⟨j, hj, c, d, rfl, hg', hc0, hd0, hcS, hdS⟩
  have hpv := (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hb
  -- an end beyond the first end of the gap is the second
  have hkey : ∀ {z z' : E}, IsStageGap K (fun m => h m ∘ φ) j z z' → h (j + 1) (φ z) = 0 →
      z ∈ segment ℝ p (AffineMap.lineMap p q v) →
      z ∈ segment ℝ p (AffineMap.lineMap p q u) ∨
        z = AffineMap.lineMap p q v ∧ z' = AffineMap.lineMap p q u := by
    intro z z' hzz hz0 hzS
    obtain ⟨w, hw, rfl⟩ := exists_lineMap_eq (hpv hzS)
    rw [lineMap_mem_segment_iff hpq hw.1 hv.1] at hzS
    rw [lineMap_mem_segment_iff hpq hw.1 hu.1]
    rcases le_or_gt w u with hwu | hwu
    · exact .inl hwu
    obtain rfl : w = v := hzS.eq_of_not_lt fun hwv => hc.apply_gap_ne_zero hg (hJ i hiJ).2
      (hJ j hj).2 (openSegment_lineMap p q huv ▸ mem_image_of_mem _ ⟨hwu, hwv⟩) hz0
    have hji := hc.index_eq (hJ j hj).2 hin hz0 hb0
    obtain rfl : j = i := by omega
    exact .inr ⟨rfl, (hc.existsUnique_gap hm (hJ j hj).1 (hJ j hj).2 hplain.1 hpqK hpq hb
      (.inr hz0)).unique hzz hg.symm⟩
  rcases hkey hg' hc0 hcS with hc' | ⟨rfl, rfl⟩
  · rcases hkey hg'.symm hd0 hdS with hd' | ⟨rfl, rfl⟩
    · exact .inr ⟨j, hj, c, d, rfl, hg', hc0, hd0, hc', hd'⟩
    · exact .inl rfl
  · exact .inl (Finset.pair_comm _ _)

/-- **Twisted stages.** Of nested stages in a mesh with disc pieces and normal traces, the plain
ones with a gap between two points of one component of the next edge are at most as many as the
segments of the mesh. -/
theorem ncard_twisted_le [T2Space N] [IsManifold (𝓡 3) ∞ N] (hc : IsNestedStages O h n)
    (hm : IsMeshed K φ h n) (hKO : φ '' K.space ⊆ O)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hN : HasNormalTraces K (fun i => h i ∘ φ) n) :
    {j | 1 ≤ j ∧ j < n ∧ IsPlainStage K (fun i => h i ∘ φ) j ∧
        ∃ a b, IsStageGap K (fun i => h i ∘ φ) j a b ∧ h (j + 1) (φ a) = 0 ∧
          h (j + 1) (φ b) = 0 ∧
          φ b ∈ connectedComponentIn {x | h (j + 1) x = 0} (φ a)}.ncard ≤
      {s | s ∈ K.faces ∧ s.card = 2}.ncard := by
  classical
  set X := {j | 1 ≤ j ∧ j < n ∧ IsPlainStage K (fun i => h i ∘ φ) j ∧
        ∃ a b, IsStageGap K (fun i => h i ∘ φ) j a b ∧ h (j + 1) (φ a) = 0 ∧
          h (j + 1) (φ b) = 0 ∧
          φ b ∈ connectedComponentIn {x | h (j + 1) x = 0} (φ a)}
  set Eg := {s | s ∈ K.faces ∧ s.card = 2}
  have : Fintype X := ((finite_lt_nat n).subset fun j hj => hj.2.1).fintype
  have : Fintype Eg := (hm.finite.subset fun s hs => hs.1).fintype
  let w : X → Eg → ZMod 2 := fun j s => gapParity K φ h {(j : ℕ)} (convexHull ℝ (s.1 : Set E))
  suffices hind : LinearIndependent (ZMod 2) w by
    have := hind.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  set J' := Finset.univ.filter fun j : X => c j ≠ 0
  set J : Finset ℕ := J'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJX : ∀ j ∈ J, j ∈ X := fun j hj => by
    obtain ⟨j', -, rfl⟩ := Finset.mem_map.1 hj
    exact j'.2
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n := fun j hj => ⟨(hJX j hj).1, (hJX j hj).2.1⟩
  have hplain : ∀ j ∈ J, IsPlainStage K (fun i => h i ∘ φ) j := fun j hj => (hJX j hj).2.2.1
  have heven : ∀ s ∈ K.faces, s.card = 2 →
      gapParity K φ h J (convexHull ℝ (s : Set E)) = 0 := fun s hs h2 => by
    have hsum' := congrFun hsum ⟨s, hs, h2⟩
    rw [Finset.sum_apply] at hsum'
    rw [gapParity_eq_sum hc hm hJ hs h2]
    simp only [J, Finset.sum_map, J', Finset.sum_filter, Function.Embedding.coeFn_mk]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hsum'
    rcases (show c j = 0 ∨ c j = 1 from (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _) with e | e <;>
      simp [e, w]
  have hiJ : (i₀ : ℕ) ∈ J := Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨by simp, hi₀⟩)
  obtain ⟨-, hin, hpi, a, b, hgap, ha0, hb0, hcomp⟩ := i₀.2
  generalize (i₀ : ℕ) = i at hiJ hin hpi hgap ha0 hb0 hcomp
  have hi : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, hin⟩
  obtain ⟨p, q, hpq, hpqK, hap, hbq⟩ := id hgap.1
  have hedge : ∀ {z : E}, z ∈ segment ℝ p q →
      ∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E) := fun hz =>
    ⟨{p, q}, hpqK, Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩
  have hchain := hc.reflTransGen_of_mem_connectedComponentIn hm hKO hD hi (hedge hap) (hedge hbq)
    ha0 hcomp
  -- the parity before a point is constant along the chain
  have key : ∀ z, Relation.ReflTransGen (fun x y => ∃ s ∈ K.faces, s.card = 3 ∧
      ArePartners (fun m => h m ∘ φ) (i + 1) s x y) a z →
      ∀ u v, u ≠ v → {u, v} ∈ K.faces → z ∈ segment ℝ u v →
        gapParity K φ h J (segment ℝ u z) = gapParity K φ h J (segment ℝ p a) := by
    intro z hz
    induction hz with
    | refl =>
      exact fun u v huv huvK hau => gapParity_congr hc hm hJ heven hi huv huvK hpq hpqK hau hap ha0
    | @tail x y _ hxy ih =>
      obtain ⟨s, hs, h3, hpart⟩ := hxy
      intro u v huv huvK hyu
      obtain ⟨p₁, hp₁, q₁, hq₁, hne₁, hx₁⟩ := hpart.2.2.1
      obtain ⟨r₁, hr₁, hr₁'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({p₁, q₁} : Finset E).card < s.card by rw [h3, Finset.card_pair hne₁]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr₁'
      obtain rfl : ({p₁, q₁, r₁} : Finset E) = s := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hp₁, hq₁, hr₁])
        (by rw [h3, Finset.card_eq_three.2 ⟨p₁, q₁, r₁, hne₁, Ne.symm hr₁'.1, Ne.symm hr₁'.2, rfl⟩])
      clear hp₁ hq₁ hr₁
      wlog hy₁ : y ∈ segment ℝ p₁ r₁ generalizing p₁ q₁
      · have he : ({q₁, p₁, r₁} : Finset E) = {p₁, q₁, r₁} := Finset.insert_comm q₁ p₁ {r₁}
        refine this q₁ p₁ hne₁.symm (segment_symm ℝ p₁ q₁ ▸ hx₁) hr₁'.symm (he.symm ▸ hs)
          (he.symm ▸ h3) (he.symm ▸ hpart) ?_
        rcases hm.partner_mem_side hN hi hs hne₁ (Ne.symm hr₁'.1) (Ne.symm hr₁'.2) hx₁ hpart with
          h' | h'
        exacts [absurd h'.1 hy₁, h'.1]
      have hsub : ∀ {z : E}, z ∈ ({q₁, r₁} : Finset E) → ({p₁, z} : Finset E) ∈ K.faces :=
        fun {z} hz => K.down_closed hs (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [Finset.insert_subset_iff]) (by simp)
      rw [gapParity_congr hc hm hJ heven hi huv huvK (Ne.symm hr₁'.1) (hsub (by simp)) hyu hy₁
          hpart.eq_zero.2,
        ← gapParity_partner hc hm hN hJ hplain hi hs hne₁ (Ne.symm hr₁'.1) (Ne.symm hr₁'.2) hx₁
          hy₁ hpart]
      exact ih p₁ q₁ hne₁ (hsub (by simp)) hx₁
  have hend := key b hchain p q hpq hpqK hbq
  rcases mem_segment_or_mem_segment hpq hap hbq with hab | hba
  · rw [gapParity_gap hc hm hJ hiJ hpi hpq hpqK hgap ha0 hb0 hap hbq hab] at hend
    simp at hend
  · rw [gapParity_gap hc hm hJ hiJ hpi hpq hpqK hgap.symm hb0 ha0 hbq hap hba] at hend
    simp at hend

end NormalSurfaces.TorusFiniteness

end
