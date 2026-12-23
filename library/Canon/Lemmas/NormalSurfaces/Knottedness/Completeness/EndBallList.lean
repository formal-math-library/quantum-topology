/-
The groups over the end lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndNodes
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# The groups over the end lakes

Each component of end lakes is given one end ball and the node of it, as a group whose chain runs
over the exits. Nodes are nested or apart, and the partner of a quad lies in no node that does
not hold the quad too, as otherwise an end lake would lie across it. So the groups with largest
nodes are apart, are collapsed into kept cells and hold the cells over all end lakes. The
receivers are at old corners, so they lie outside the bundle.

## Main results

* `PatternedComplex.IsCollapseList.of_kept`: a collapse list from kept receivers.
* `PatternedComplex.Pattern.seg_zero_notMem_productDarts`: old corners are outside the bundle.
* `PatternedComplex.Pattern.IsEndNode.glue_mem_of_mem_productDarts`: whole classes.
* `PatternedComplex.Pattern.IsEndNode.isInwardGap`: the classes in a node are incoherent.
* `PatternedComplex.Pattern.exists_endRecords`: the groups with largest nodes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {C : PatternedComplex}

/-- Groups apart, each with a chain of its own glued to kept darts, make a collapse list. -/
theorem IsCollapseList.of_kept {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (hdis : rs.Pairwise fun r r' => Disjoint r.node r'.node)
    (hout : ∀ r ∈ rs, r.out ≠ [] ∧ ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∈ C.keptDarts rs)
    (hcoll : ∀ r ∈ rs, C.IsCollapsible V r) : C.IsCollapseList V rs := by
  refine ⟨hdis, fun r hr o ho => ⟨((hout r hr).2 o ho).1,
    (mem_filter.1 ((hout r hr).2 o ho).2).2 r hr⟩, fun r hr => ?_, hcoll⟩
  obtain ⟨o, l, hol⟩ := List.exists_cons_of_ne_nil (hout r hr).1
  simp only [CapRecord.isInto, CapRecord.receiver, hol, List.head?_cons, Option.map_some,
    Option.elim_some, decide_eq_true_eq]
  exact ((hout r hr).2 o (hol ▸ List.mem_cons_self ..)).2

namespace Pattern

variable {P : C.Pattern} {s : Point P.count → Bool}

/-- A parallel gap is between two points. -/
private theorem index_of_parallel {x : Place P.count} (h : P.IsParallelGap x) :
    0 < x.2.1 ∧ x.2.1 < P.count x.1 := by
  obtain ⟨p, q, rfl, hq, -⟩ := h x (Setoid.refl' _ _)
  obtain ⟨hd, hi⟩ := P.gapBefore_eq_iff.1 hq
  have hlt : q.2.1 < P.count p.1 := lt_of_lt_of_eq q.2.2 (congrArg P.count hd)
  simp only [Point.place, Fin.val_succ] at hi ⊢
  omega

/-- **The darts at old corners are outside the bundle.** -/
theorem seg_zero_notMem_productDarts {x : Fin C.size} :
    cutEquiv P (.seg ⟨x, 0⟩) ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply, mem_parallelGaps]
  exact fun h => lt_irrefl 0 (index_of_parallel h).1

namespace IsEndBall

variable {b : Bool} {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- An end ball has an exit. -/
theorem exists_isExit (h : P.IsEndBall s K b U) : ∃ e, P.IsExit K U e := by
  obtain ⟨p, hp⟩ := h.exists_frontier
  obtain ⟨e, he, hk, a, rfl | rfl⟩ := h.frontier p hp
  · exact ⟨e, he, hk, a, hp⟩
  · obtain ⟨hU, hn⟩ := hp
    rw [h.arc] at hU
    rw [← P.arc_gluePoint, h.arc] at hn
    exact ⟨e, he, hk, a, hU, hn⟩

/-- The region glued to a quad begins at an old corner. -/
theorem glue_seg_eq (h : P.IsEndBall s K b U) {e : Fin C.size} (he : P.IsExit K U e) :
    (C.cut P).glue (cutEquiv P (.seg ⟨C.flip e, 0⟩)) =
      cutEquiv P (.seg ⟨C.glue (C.flip e), 0⟩) := by
  rw [cut_glue, cutGlue, if_pos he.2.1]
  exact congrArg (cutEquiv P) (congrArg CutDart.seg
    (Place.ext_val rfl (by simp [P.count_flip, h.count_eq_zero he.1])))

end IsEndBall

/-- **The partner of a quad is in no other node without the quad**: it would be a quad there, and
an end lake would lie across it. -/
theorem IsEndNode.mem_or_eq_of_glue_seg_mem {b b' : Bool} {K K' : Finset (Fin C.size)}
    {U U' : Point P.count → Prop} {N' : Finset (Fin (C.cut P).size)}
    {hb' : P.IsEndBall s K' b' U'} (h' : P.IsEndNode hb' N') (hb : P.IsEndBall s K b U)
    {e : Fin C.size} (he : P.IsExit K U e)
    (hg : (C.cut P).glue (cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∈ N') :
    cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ N' ∨ b = b' ∧ K = K' := by
  by_cases hW : (C.cut P).glue (cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∈ P.frontierRegions K' U'
  swap
  · left
    have := h'.glue_mem_of_notMem hg hW
    rwa [(C.cut P).glue_glue] at this
  right
  rw [hb.glue_seg_eq he] at hg hW
  have hx : P.count (C.glue (C.flip e)) = 0 := by
    rw [P.count_glue, P.count_flip, hb.count_eq_zero he.1]
  have hK' := flip_mem_of_isEndQuadDart hx ((h'.quad_mem _ hW).1 hg)
  exact IsEndLakes.eq_of_mem hb.isEndLakes hb'.isEndLakes
    (hb.isEndLakes.closed e he.1 he.2.1 (hb'.isEndLakes.isEndLake _ hK')) hK'

/-- **The quads under the frontier and their partners are outside the bundle.** -/
theorem IsEndBall.frontierRegions_notMem_productDarts {b : Bool} {K : Finset (Fin C.size)}
    {U : Point P.count → Prop} (h : P.IsEndBall s K b U) {d : Fin (C.cut P).size}
    (hd : d ∈ P.frontierRegions K U) :
    d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  have key : ∀ v, P.IsEndQuadDart K U v → ¬ P.IsParallelGap (dartGap v) ∧
      ¬ P.IsParallelGap (dartGap (P.cutGlue v)) := by
    rintro v ⟨e, ⟨he, hk, -⟩, a, hv⟩
    have hend := h.arc_endPoint_spec he a
    have hkr : C.kind (C.rot e) = .glued := by rw [kind_rot]; exact hk
    have hka : C.kind (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 = .glued := (P.kind_arc _).trans hkr
    have hc : P.count (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 =
        P.count (C.flip (C.rot (C.next e))) := congrArg P.count hend.1
    rcases hv with rfl | rfl | rfl | rfl <;> refine ⟨fun hp => ?_, fun hp => ?_⟩ <;>
      try rw [cutGlue] at hp
    · exact lt_irrefl 0 (index_of_parallel hp).1
    · rw [if_pos hk] at hp
      have := (index_of_parallel hp).2
      simp [dartGap, P.count_glue] at this
    · exact lt_irrefl 0 (index_of_parallel hp).1
    · rw [if_pos hkr] at hp
      have := (index_of_parallel hp).2
      simp [dartGap, P.count_glue] at this
    · have := (index_of_parallel hp).2
      simp only [dartGap, Point.place, Fin.val_succ] at this
      omega
    · rw [if_pos hkr, dartGap, P.arc_gluePoint, P.arc_arc] at hp
      have := (index_of_parallel hp).2
      simp only [Point.place, Fin.val_succ, P.val_gluePoint (p := ⟨C.rot e, ⟨0, a⟩⟩) hkr,
        fst_gluePoint, P.count_glue] at this
      omega
    · have := (index_of_parallel hp).2
      simp only [dartGap, Point.place, Fin.val_succ] at this
      omega
    · rw [if_pos (show C.kind (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place.1 = .glued from hka)] at hp
      have := (index_of_parallel hp).1
      simp only [dartGap, Point.place, Fin.val_succ] at this
      omega
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply, mem_parallelGaps]
  rcases mem_frontierRegions.1 hd with hu | hu
  · exact (key u hu).1
  · have := (key _ hu).2
    rwa [P.cutGlue_cutGlue] at this

/-- **The gluing keeps a node inside the bundle**: a node holds the classes it meets. -/
theorem IsEndNode.glue_mem_of_mem_productDarts {b : Bool} {K : Finset (Fin C.size)}
    {U : Point P.count → Prop} {N : Finset (Fin (C.cut P).size)} {hb : P.IsEndBall s K b U}
    (h : P.IsEndNode hb N) {d : Fin (C.cut P).size} (hd : d ∈ N)
    (hp : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).glue d ∈ N :=
  h.glue_mem_of_notMem hd fun hW => hb.frontierRegions_notMem_productDarts hW hp

/-- **A parallel gap in a node is inward** for the sign whose upper sides face the lakes: both
sheets at it belong to the lower copy of the ball. -/
theorem IsEndNode.isInwardGap {b : Bool} {K : Finset (Fin C.size)}
    {U : Point P.count → Prop} {N : Finset (Fin (C.cut P).size)} {hb : P.IsEndBall s K b U}
    (h : P.IsEndNode hb N) (hs : P.IsCoorientation s) {x : Place P.count}
    (hx : cutEquiv P (.seg x) ∈ N) (hpar : P.IsParallelGap x) :
    P.IsInwardGap (fun p => s p ^^ b) x := by
  obtain ⟨p, q, hp, hq, -⟩ := hpar x (Setoid.refl' _ _)
  have hlow : ∀ (y : Place P.count) (r : Point P.count), P.gapBefore r = y →
      cutEquiv P (.seg y) ∈ N → s r = b := fun y r hr hy => by
    obtain ⟨h₁, h₂⟩ := P.gapBefore_eq_iff.1 hr
    have : cutEquiv P (.along r) ∈ N := by
      rw [← P.cutNext_seg_eq_along h₁ h₂, ← cut_next, h.next_mem]
      exact hy
    rw [← h.flip_mem, cut_flip] at this
    exact ((h.beside_mem r).1 this).2
  have hf : s (P.flipPoint p) = b := by
    refine hlow (P.flipGap x) _ ?_ (by rwa [← cut_flip_seg, h.flip_mem])
    subst hp
    refine Place.ext_val (P.fst_flipPoint p) ?_
    have := p.2.2
    simp only [gapBefore, flipGap, reverseGap, Point.place, Fin.val_succ, Fin.val_castSucc,
      P.val_flipPoint]
    omega
  rw [hs.flip] at hf
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · show (s p ^^ b) = true
    rw [← hf]
    cases s p <;> rfl
  · show (s q ^^ b) = false
    rw [hlow x q hq hx, Bool.xor_self]

variable (P s) in
/-- The group is the node of an end ball with the exits as chain. -/
def IsEndRecord (r : (C.cut P).CapRecord) : Prop :=
  ∃ b K U, ∃ h : P.IsEndBall s K b U, P.IsEndNode h r.node ∧
    ∀ o, o ∈ r.out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)

/-- The named edge of a region of the chain is an exit with an arc opposite, glued to an old
corner. -/
theorem IsEndRecord.of_mem_out {r : (C.cut P).CapRecord} (hr : P.IsEndRecord s r)
    {o : Fin (C.cut P).size} (ho : o ∈ r.out) :
    (∃ q, (C.cut P).next ((C.cut P).next o) = cutEquiv P (.along q)) ∧
      ∃ x, (C.cut P).glue o = cutEquiv P (.seg ⟨x, 0⟩) := by
  obtain ⟨b, K, U, h, -, hout⟩ := hr
  obtain ⟨e, he, rfl⟩ := (hout o).1 ho
  obtain ⟨a, -⟩ := he.2.2
  obtain ⟨q₁, q₂, -, -⟩ := h.cutNext_quad he.1 a
  exact ⟨⟨_, by rw [cut_next, q₁, cut_next, q₂]⟩, _, h.glue_seg_eq he⟩

/-- Of finite sets that are nested or apart the largest are apart, and every set is in one of
them. -/
theorem exists_maximal_apart {ι α : Type*} [Fintype ι] (f : ι → Finset α)
    (hf : ∀ i j, ¬ Disjoint (f i) (f j) → f i ⊆ f j ∨ f j ⊆ f i) :
    ∃ J : Finset ι, (∀ i ∈ J, ∀ j ∈ J, ¬ Disjoint (f i) (f j) → i = j) ∧
      ∀ i, ∃ j ∈ J, f i ⊆ f j := by
  classical
  let S := (univ.image f).filter fun M => ∀ i, M ⊆ f i → M = f i
  have hpick : ∀ M : S, ∃ i, f i = M.1 := fun M => by
    obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 M.2).1
    exact ⟨i, hi⟩
  choose g hg using hpick
  refine ⟨univ.image g, fun i hi j hj hd => ?_, fun i => ?_⟩
  · obtain ⟨M, -, rfl⟩ := mem_image.1 hi
    obtain ⟨M', -, rfl⟩ := mem_image.1 hj
    refine congrArg g (Subtype.ext ?_)
    rcases hf _ _ hd with h | h <;> rw [hg, hg] at h
    · exact ((mem_filter.1 M.2).2 (g M') (by rwa [hg])).trans (hg M')
    · exact (((mem_filter.1 M'.2).2 (g M) (by rwa [hg])).trans (hg M)).symm
  · obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
      ((univ.image f).filter (f i ⊆ ·)) Finset.card
      ⟨_, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), subset_rfl⟩⟩
    obtain ⟨hMi, hsub⟩ := mem_filter.1 hM
    have hMS : M ∈ S := mem_filter.2 ⟨hMi, fun k hk => Finset.eq_of_subset_of_card_le hk
      (hmax _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), hsub.trans hk⟩))⟩
    exact ⟨g ⟨M, hMS⟩, mem_image_of_mem _ (mem_univ _), (hg ⟨M, hMS⟩).symm ▸ hsub⟩

open scoped Classical in
/-- **The groups with largest nodes**: from one group for each component of end lakes, groups
apart, each glued to kept darts, that hold the cells over all end lakes. -/
theorem exists_endRecords (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hsep : ¬ C.IsNull fun d => (P.count d : ZMod 2)) {R : (C.cut P).CapRecord → Prop}
    (hrec : ∀ b K, P.IsEndLakes s b K → ∃ U, ∃ h : P.IsEndBall s K b U,
      ∃ r : (C.cut P).CapRecord, P.IsEndNode h r.node ∧
        (∀ o, o ∈ r.out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∧ R r) :
    ∃ es : List (C.cut P).CapRecord, es.Pairwise (fun r r' => Disjoint r.node r'.node) ∧
      (∀ r ∈ es, P.IsEndRecord s r ∧ R r) ∧
      (∀ r ∈ es, r.out ≠ [] ∧ ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∈ (C.cut P).keptDarts es) ∧
      ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts es := by
  choose U hU r hN hout hR using hrec
  let ι := {k : Bool × Finset (Fin C.size) // P.IsEndLakes s k.1 k.2}
  let node : ι → Finset (Fin (C.cut P).size) := fun i => (r _ _ i.2).node
  have hmeet : ∀ i j : ι, ¬ Disjoint (node i) (node j) → node i ⊆ node j ∨ node j ⊆ node i := by
    intro i j hij
    by_cases hKK : Disjoint i.1.2 j.1.2
    · exact (hN _ _ i.2).subset_or_subset (hN _ _ j.2) hs hconn hsep hKK hij
    · obtain ⟨e, he, he'⟩ := Finset.not_disjoint_iff.1 hKK
      obtain ⟨hb, hK⟩ := IsEndLakes.eq_of_mem i.2 j.2 he he'
      obtain rfl : i = j := Subtype.ext (Prod.ext hb hK)
      exact Or.inl subset_rfl
  obtain ⟨J, hapart, hmax⟩ := exists_maximal_apart node hmeet
  let rec' : ι → (C.cut P).CapRecord := fun i => r _ _ i.2
  refine ⟨J.toList.map rec', List.pairwise_map.2 ?_, ?_, ?_, fun e he => ?_⟩
  · exact J.nodup_toList.imp_of_mem fun {i j} hi hj hne => of_not_not fun hd =>
      hne (hapart i (mem_toList.1 hi) j (mem_toList.1 hj) hd)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨⟨_, _, _, _, hN _ _ i.2, hout _ _ i.2⟩, hR _ _ i.2⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hNi := hN _ _ i.2
    have hb := hU _ _ i.2
    refine ⟨fun hnil => ?_, fun o ho => ?_⟩
    · obtain ⟨e, he⟩ := hb.exists_isExit
      exact List.not_mem_nil (hnil ▸ (hout _ _ i.2 _).2 ⟨e, he, rfl⟩)
    obtain ⟨e, he, rfl⟩ := (hout _ _ i.2 o).1 ho
    have hoi : cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ (rec' i).node :=
      (hNi.seg_flip_mem_iff (hb.count_eq_zero he.1)).2 (hNi.seg_mem he.1)
    refine ⟨hoi, mem_filter.2 ⟨mem_univ _, fun y hy hgy => ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    refine hNi.glue_seg_notMem he ?_
    suffices hij : i = j from hij ▸ hgy
    rcases (hN _ _ j.2).mem_or_eq_of_glue_seg_mem hb he hgy with ho' | ⟨hb₂, hK₂⟩
    · exact hapart i (mem_toList.1 hi) j (mem_toList.1 hj)
        (Finset.not_disjoint_iff.2 ⟨_, hoi, ho'⟩)
    · exact Subtype.ext (Prod.ext hb₂ hK₂)
  · obtain ⟨b, K, heK, hK⟩ := he.exists_isEndLakes hs
    obtain ⟨j, hj, hsub⟩ := hmax ⟨(b, K), hK⟩
    intro hkept
    exact (mem_filter.1 hkept).2 _ (List.mem_map.2 ⟨j, mem_toList.2 hj, rfl⟩)
      (hsub ((hN _ _ hK).seg_mem heK))

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
