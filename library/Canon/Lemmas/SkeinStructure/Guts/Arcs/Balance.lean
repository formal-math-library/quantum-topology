/-
Merging blocks until every pair that is not kept is glued inside one block.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Moves
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Rim
import Canon.Manifold3.ProductDisc

/-!
# Balanced blocks

Blocks are balanced, for a set of kept pairs, when every other pair is glued inside one block and
each block has one and a marked point.  Merging along the other pairs balances the blocks, as a
block with kept pairs alone would be all of the manifold off their rectangles.

## Main definitions

* `SkeinStructure.Guts.Blocks.Admissible`, `SkeinStructure.Guts.Blocks.Balanced`.

## Main results

* `SkeinStructure.Guts.Blocks.exists_balanced`: balanced blocks with the same kept rectangles.
-/

open Set Topology Metric Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

/-- The kept pairs have marked ends and essential rectangles. -/
structure Admissible (B : Blocks P W b k) (keep : Finset (Fin k)) : Prop where
  ends (e : Fin k) (he : e ∈ keep) (o : Bool) (t : I) (ht : t = 0 ∨ t = 1) :
    B.arc (e, o) t ∈ B.marked (B.owner (e, o))
  essential (e : Fin k) (he : e ∈ keep) : IsEssentialProductDisc P (B.rectangle e)

/-- The pairs that are not kept are glued inside blocks, one at least in each, and each block has
a marked point. -/
structure Balanced (B : Blocks P W b k) (keep : Finset (Fin k)) : Prop
    extends Admissible B keep where
  self (i : Fin k) (hi : i ∉ keep) : B.owner (i, false) = B.owner (i, true)
  hasSelf (r : Fin b) : ∃ i, i ∉ keep ∧ B.owner (i, false) = r
  marked (r : Fin b) : (B.marked r).Nonempty

/-- The two arcs of a pair that is not kept are in one block. -/
theorem Balanced.owner_eq {B : Blocks P W b k} {keep : Finset (Fin k)} (h : B.Balanced keep)
    {i : Fin k} (hi : i ∉ keep) (o o' : Bool) : B.owner (i, o) = B.owner (i, o') := by
  cases o <;> cases o' <;> first | rfl | exact h.self i hi | exact (h.self i hi).symm

/-- A rectangle is not empty. -/
theorem rectangle_nonempty (B : Blocks P W b k) (e : Fin k) : (B.rectangle e).Nonempty :=
  range_nonempty _

/-- Different pairs have different rectangles. -/
theorem rectangle_injective (B : Blocks P W b k) : Function.Injective B.rectangle := fun e e' h => by
  by_contra hne
  obtain ⟨x, hx⟩ := B.rectangle_nonempty e
  exact disjoint_left.1 (B.rectangle_disjoint hne) hx (h ▸ hx)

/-- The centre of a block is on no rectangle and in no other block. -/
theorem eq_of_block_center (B : Blocks P W b k) {r r' : Fin b}
    {p' : closedBall (0 : ℂ) 1 × I}
    (h : B.block r (⟨0, mem_closedBall_self zero_le_one⟩, 0) = B.block r' p') :
    r = r' ∧ (⟨0, mem_closedBall_self zero_le_one⟩, 0) = p' :=
  B.eq_of_notMem_arc h fun j _ t ht => by
    have := B.norm_arc j t
    rw [ht] at this
    norm_num at this

/-- The centre of a block is on no rectangle. -/
theorem center_notMem_rectangle (B : Blocks P W b k) (r : Fin b) (e : Fin k) :
    B.block r (⟨0, mem_closedBall_self zero_le_one⟩, 0) ∉ B.rectangle e := by
  intro h
  obtain ⟨t, s, hs⟩ := (B.mem_rectangle_iff false).1 h
  have h' := congrArg (fun p => ‖(p.1 : ℂ)‖) (B.eq_of_block_center hs.symm).2
  simp [B.norm_arc] at h'

variable {side : Bool → Fin (b + 1)} {f l : Bool → ℝ} {C : Blocks P W b k}
  {F : Blocks P W (b + 1) (k + 1)} {e : Fin (k + 1)} {M : ChordModel side f l}

/-- A finer point over a point of an arc is on the finer arc. -/
theorem Refines.arc_eq (h : Refines C F e M) {r : Fin (b + 1)}
    {z : closedBall (0 : ℂ) 1} {i : Fin k} {o : Bool} {t : I} (hi : C.owner (i, o) = M.index r)
    (hz : C.arc (i, o) t = M.map r z) :
    F.owner (e.succAbove i, o) = r ∧ F.arc (e.succAbove i, o) t = z := by
  rw [h.owner_succAbove] at hi
  rw [h.arc_succAbove] at hz
  rcases M.eq_of_map_eq _ _ _ _ hi hz with h' | ⟨o', u, h1, h2, -⟩
  · exact h'
  · rw [← h.owner_chord] at h1
    rw [← h.arc_chord] at h2
    exact absurd (congrArg Prod.fst (F.arc_eq_arc h1 h2).1) (Fin.succAbove_ne e i)

/-- An end of an arc is marked before and after together. -/
theorem Refines.end_marked_iff (h : Refines C F e M) (i : Fin k) (o : Bool) (t : I) :
    C.arc (i, o) t ∈ C.marked (C.owner (i, o)) ↔
      F.arc (e.succAbove i, o) t ∈ F.marked (F.owner (e.succAbove i, o)) := by
  rw [h.arc_succAbove, h.owner_succAbove, h.marked_iff]

/-- Kept rectangles before and after a move. -/
theorem Refines.image_rectangle (h : Refines C F e M) {keep : Finset (Fin (k + 1))}
    (he : e ∉ keep) :
    C.rectangle '' ↑(Finset.univ.filter fun i => e.succAbove i ∈ keep) =
      F.rectangle '' (keep : Set (Fin (k + 1))) := by
  ext Q
  simp only [mem_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
    Finset.mem_coe, h.rectangle_eq]
  refine ⟨fun ⟨i, hi, hQ⟩ => ⟨_, hi, hQ⟩, fun ⟨j, hj, hQ⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = e => he (h ▸ hj))
  exact ⟨i, hj, hQ⟩

/-- The number of kept pairs does not change. -/
theorem card_filter_succAbove {keep : Finset (Fin (k + 1))} {e : Fin (k + 1)} (he : e ∉ keep) :
    (Finset.univ.filter fun i => e.succAbove i ∈ keep).card = keep.card := by
  refine Finset.card_bij (fun i _ => e.succAbove i) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ hij => Fin.succAbove_right_injective hij) fun j hj => ?_
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = e => he (h ▸ hj))
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩

/-- A merge keeps the kept pairs admissible. -/
theorem Refines.admissible_coarse (h : Refines C F e M) {keep : Finset (Fin (k + 1))}
    (ha : F.Admissible keep) :
    C.Admissible (Finset.univ.filter fun i => e.succAbove i ∈ keep) where
  ends i hi o t ht := (h.end_marked_iff i o t).2 (ha.ends _ (Finset.mem_filter.1 hi).2 o t ht)
  essential i hi := h.rectangle_eq i ▸ ha.essential _ (Finset.mem_filter.1 hi).2

/-- A block without an arc to another block is everything. -/
theorem exists_keep_owner (B : Blocks P W b k) [T2Space X] (hW : IsPreconnected W)
    {keep : Finset (Fin k)} (hself : ∀ i ∉ keep, B.owner (i, false) = B.owner (i, true))
    {r r' : Fin b} (hr : r' ≠ r) : ∃ i ∈ keep, ∃ o, B.owner (i, o) = r := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  let A := range (B.block r)
  let A' := ⋃ q ∈ {q : Fin b | q ≠ r}, range (B.block q)
  have hA : IsClosed A := (isCompact_range (B.block r).continuous).isClosed
  have hA' : IsClosed A' := (toFinite _).isClosed_biUnion fun q _ =>
    (isCompact_range (B.block q).continuous).isClosed
  have hcov : W ⊆ A ∪ A' := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset hx)
    by_cases h : q = r
    · subst h
      exact Or.inl hq
    · exact Or.inr (mem_iUnion₂.2 ⟨q, h, hq⟩)
  obtain ⟨x, -, ⟨p, rfl⟩, hx'⟩ := (isPreconnected_closed_iff.1 hW) A A' hA hA' hcov
    ⟨_, B.block_mem r (⟨0, mem_closedBall_self zero_le_one⟩, 0), mem_range_self _⟩
    ⟨_, B.block_mem r' (⟨0, mem_closedBall_self zero_le_one⟩, 0),
      mem_iUnion₂.2 ⟨r', hr, mem_range_self _⟩⟩
  obtain ⟨q, hq, p', hp⟩ := mem_iUnion₂.1 hx'
  rcases B.eq_of_block_eq _ _ _ _ hp with ⟨h, -⟩ | ⟨⟨i, o⟩, t, h1, -, h2, -, -⟩
  · exact hq h
  · by_cases hi : i ∈ keep
    · exact hno i hi (!o) h2.symm
    · refine hq ?_
      rw [h1, h2]
      cases o
      · exact hself i hi
      · exact (hself i hi).symm

/-- A block whose arcs are all kept holds the manifold off the kept rectangles, so it is the only
block. -/
theorem compl_subset_range_of_keep_only [T2Space X] (B : Blocks P W b k) {keep : Finset (Fin k)}
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    {r : Fin b} (hm : (B.marked r).Nonempty) (hkeep : ∀ j, B.owner j = r → j.1 ∈ keep)
    (hsep : IsPreconnected (⋃₀ (B.rectangle '' (keep : Set (Fin k))))ᶜ) :
    (⋃₀ (B.rectangle '' (keep : Set (Fin k))))ᶜ ⊆ range (B.block r) ∧ ∀ q, q = r := by
  have hfree := B.freeRim_subset_marked hm fun j hj t ht =>
    hj ▸ hend j.1 (hkeep j hj) j.2 t ht
  let K := ⋃₀ (B.rectangle '' (keep : Set (Fin k)))
  have hrect : ∀ j, j.1 ∈ keep → ∀ t s, B.block (B.owner j) (B.arc j t, s) ∈ K := fun j hj t s =>
    ⟨_, ⟨j.1, hj, rfl⟩, (B.mem_rectangle_iff j.2).2 ⟨t, s, rfl⟩⟩
  let others := ⋃ q ∈ {q : Fin b | q ≠ r}, range (B.block q)
  have hoc : IsClosed others := (toFinite _).isClosed_biUnion fun q _ =>
    (isCompact_range (B.block q).continuous).isClosed
  have hsub : Kᶜ ∩ range (B.block r) ⊆ interior W \ others := by
    rintro _ ⟨hx, ⟨z, s⟩, rfl⟩
    constructor
    · by_cases hz : ‖(z : ℂ)‖ = 1
      · by_cases hfr : z ∈ B.freeRim r
        · exact (B.marked_mem r z (hfree hfr) s).1
        · simp only [freeRim, mem_ofPred_eq, hz, true_and, not_forall, not_or,
            exists_prop] at hfr
          obtain ⟨j, hj, t, ht, h0, h1⟩ := hfr
          exact B.mem_interior r z s (Or.inr ⟨j, t, hj, h0, h1, ht⟩)
      · exact B.mem_interior r z s
          (Or.inl (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hz))
    · intro ho
      obtain ⟨q, hq, p, hp⟩ := mem_iUnion₂.1 ho
      rcases B.eq_of_block_eq _ _ _ _ hp.symm with ⟨h, -⟩ | ⟨j, t, h1, h2, -, -, -⟩
      · exact hq h.symm
      · simp only at h2
        subst h1 h2
        exact hx (hrect j (hkeep j rfl) t s)
  have hcover : interior W \ others ⊆ range (B.block r) := by
    rintro x ⟨hx, hxo⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset (interior_subset hx))
    by_cases h : q = r
    · exact h ▸ hq
    · exact absurd (mem_iUnion₂.2 ⟨q, h, hq⟩) hxo
  have hAc : IsClosed (range (B.block r)) := (isCompact_range (B.block r).continuous).isClosed
  have hall : Kᶜ ⊆ range (B.block r) := by
    refine Subset.trans ?_ hcover
    refine hsep.subset_left_of_subset_union (v := (range (B.block r))ᶜ)
      (isOpen_interior.sdiff hoc) hAc.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (hcover hx)) (fun x hx => ?_)
      ⟨B.block r (⟨0, mem_closedBall_self zero_le_one⟩, 0), ?_, ?_⟩
    · by_cases h : x ∈ range (B.block r)
      · exact Or.inl (hsub ⟨hx, h⟩)
      · exact Or.inr h
    · rintro ⟨_, ⟨e, -, rfl⟩, he⟩
      exact B.center_notMem_rectangle r e he
    · exact hsub ⟨fun ⟨_, ⟨e, _, h⟩, he⟩ => B.center_notMem_rectangle r e (h ▸ he),
        mem_range_self _⟩
  refine ⟨hall, fun q => ?_⟩
  obtain ⟨p, hp⟩ := hall (a := B.block q (⟨0, mem_closedBall_self zero_le_one⟩, 0))
    (fun ⟨_, ⟨e, _, h⟩, he⟩ => B.center_notMem_rectangle q e (h ▸ he))
  exact (B.eq_of_block_center hp.symm).1

/-- Blocks whose other pairs are all glued inside blocks are balanced. -/
theorem balanced_of_self [T2Space X] (hW : IsPreconnected W) (B : Blocks P W b k)
    {keep : Finset (Fin k)} (ha : B.Admissible keep)
    (hself : ∀ i ∉ keep, B.owner (i, false) = B.owner (i, true))
    (hm : ∃ r, (B.marked r).Nonempty)
    (hsep : IsPreconnected (⋃₀ (B.rectangle '' (keep : Set (Fin k))))ᶜ)
    (hne : W ≠ univ ∨ (k : ℤ) - b ≠ keep.card - 1) : B.Balanced keep := by
  have hmk : ∀ r, (B.marked r).Nonempty := by
    intro r
    obtain ⟨r₀, hr₀⟩ := hm
    by_cases h : r₀ = r
    · exact h ▸ hr₀
    · obtain ⟨i, hi, o, hio⟩ := B.exists_keep_owner hW hself h
      exact ⟨_, hio ▸ ha.ends i hi o 0 (Or.inl rfl)⟩
  refine ⟨ha, hself, fun r => ?_, hmk⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hkeep : ∀ j, B.owner j = r → j.1 ∈ keep := by
    rintro ⟨i, o⟩ hj
    by_contra hi
    refine hno i hi ?_
    cases o
    · exact hj
    · exact (hself i hi).trans hj
  obtain ⟨hall, honly⟩ := B.compl_subset_range_of_keep_only ha.ends (hmk r) hkeep hsep
  have hKW : ⋃₀ (B.rectangle '' (keep : Set (Fin k))) ⊆ W :=
    sUnion_subset (by rintro _ ⟨e, -, rfl⟩; exact B.rectangle_subset e)
  rcases hne with hne | hne
  · refine hne (eq_univ_of_forall fun x => ?_)
    by_cases hx : x ∈ ⋃₀ (B.rectangle '' (keep : Set (Fin k)))
    · exact hKW hx
    · obtain ⟨p, rfl⟩ := hall hx
      exact B.block_mem r p
  · have hb : b = 1 := by
      refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h => (h ▸ r).elim0)
      by_contra h
      have h0 := honly ⟨0, by omega⟩
      have h1 := honly ⟨1, by omega⟩
      rw [← h1] at h0
      simp at h0
    have huniv : keep = Finset.univ :=
      Finset.eq_univ_of_forall fun i => hkeep (i, false) (honly _)
    rw [hb, huniv, Finset.card_univ, Fintype.card_fin] at hne
    simp at hne

/-- **Balanced blocks.**  Merging gives balanced blocks with the same kept rectangles and the
same difference of the numbers of pairs and blocks. -/
theorem exists_balanced [T2Space X] (hW : IsPreconnected W) :
    ∀ {b k : ℕ} (B : Blocks P W b k) (keep : Finset (Fin k)), B.Admissible keep →
      (∃ r, (B.marked r).Nonempty) →
      IsPreconnected (⋃₀ (B.rectangle '' (keep : Set (Fin k))))ᶜ →
      (W ≠ univ ∨ (k : ℤ) - b ≠ keep.card - 1) →
      ∃ (b' k' : ℕ) (B' : Blocks P W b' k') (keep' : Finset (Fin k')), B'.Balanced keep' ∧
        B'.rectangle '' (keep' : Set (Fin k')) = B.rectangle '' (keep : Set (Fin k)) ∧
        (k' : ℤ) - b' = k - b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro k B keep ha hm hsep hne
    by_cases hself : ∀ i ∉ keep, B.owner (i, false) = B.owner (i, true)
    · exact ⟨b, k, B, keep, balanced_of_self hW B ha hself hm hsep hne, rfl, rfl⟩
    · simp only [not_forall, exists_prop] at hself
      obtain ⟨e, he, hoe⟩ := hself
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ B.owner (e, false)).elim0
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ e).elim0
      obtain ⟨C, M, hC, -⟩ := B.exists_merge e hoe
      obtain ⟨r, z, hz⟩ := hm
      obtain ⟨b', k', B', keep', h1, h2, h3⟩ := ih b (Nat.lt_succ_self b) C
        (Finset.univ.filter fun i => e.succAbove i ∈ keep) (hC.admissible_coarse ha)
        ⟨_, _, (hC.marked_iff r z).1 hz⟩ (hC.image_rectangle he ▸ hsep)
        (hne.imp_right fun h => by rw [card_filter_succAbove he]; push_cast at h ⊢; omega)
      exact ⟨b', k', B', keep', h1, h2.trans (hC.image_rectangle he), by push_cast at h3 ⊢; omega⟩

end Blocks

end SkeinStructure.Guts

end
