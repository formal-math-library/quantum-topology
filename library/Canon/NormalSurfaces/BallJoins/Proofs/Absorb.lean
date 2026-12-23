/-
Balls with one neighbour absorbed in a filling.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Filling
import Canon.NormalSurfaces.BallJoins.Proofs.Joins

/-!
# Absorbing balls with one neighbour

A ball of a filling whose part touches one other part only is joined to the ball over that part
along their cap.  Doing this for any number of such balls at once gives a filling of the division
in which their parts have changed sides.

## Main definitions

* `NormalSurfaces.BallFilling.Absorbs`: each part kept or sent to its only neighbour.
* `NormalSurfaces.BallFilling.absorb`: the new filling.

## Main results

* `NormalSurfaces.BallFilling.solid_absorb`: the balls over a side afterwards.
-/

open Set Topology BallCut

namespace NormalSurfaces

namespace BallFilling

variable {X : Type*} [TopologicalSpace X] {R : Set X} {side : Bool → Set X}
  (F : BallFilling R side)

/-- A map that keeps a part or sends it to the only part that it touches, which is kept. -/
structure Absorbs (n : F.index → F.index) : Prop where
  /-- A target is kept. -/
  idem : ∀ i, n (n i) = n i
  /-- A part that is sent touches its target. -/
  touches : ∀ i, n i ≠ i → (F.part i ∩ F.part (n i)).Nonempty
  /-- It touches no other part. -/
  unique : ∀ i, n i ≠ i → ∀ k, k ≠ i → k ≠ n i → Disjoint (F.part i) (F.part k)

variable {F} {n : F.index → F.index}

/-- Touching parts are sent to one part or both kept. -/
theorem Absorbs.eq_or_fixed (h : F.Absorbs n) {i j : F.index} (hij : i ≠ j)
    (hne : (F.part i ∩ F.part j).Nonempty) : n i = n j ∨ n i = i ∧ n j = j := by
  by_cases hi : n i = i
  · by_cases hj : n j = j
    · exact .inr ⟨hi, hj⟩
    have : i = n j := by
      by_contra e
      obtain ⟨x, hxi, hxj⟩ := hne
      exact disjoint_left.1 (h.unique j hj i hij e) hxj hxi
    exact .inl (hi.trans this)
  · have : j = n i := by
      by_contra e
      obtain ⟨x, hxi, hxj⟩ := hne
      exact disjoint_left.1 (h.unique i hi j hij.symm e) hxi hxj
    exact .inl (this ▸ (h.idem i).symm)

/-- Where parts over different kept parts meet, both are kept. -/
theorem Absorbs.fixed_of_mem (h : F.Absorbs n) {k l i j : F.index} (hi : n i = k) (hj : n j = l)
    (hkl : k ≠ l) {x : X} (hxi : x ∈ F.block i) (hxj : x ∈ F.block j) : i = k ∧ j = l := by
  have hij : i ≠ j := fun e => hkl (hi.symm.trans (e ▸ hj))
  have hne := F.part_inter_nonempty hij ⟨x, hxi, hxj⟩
  rcases h.eq_or_fixed hij hne with e | ⟨e, e'⟩
  · exact absurd (hi.symm.trans (e.trans hj)) hkl
  · exact ⟨e.symm.trans hi, e'.symm.trans hj⟩

variable [T2Space X]

/-- The balls sent to a kept part are joined to a ball, bounded by its part and what it has in
common with the other joined balls. -/
private theorem Absorbs.isBallPair_joined (h : F.Absorbs n) (k : {k // n k = k}) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (⋃ i : {i // n i = k.1}, F.block i)
      ((⋃ i : {i // n i = k.1}, F.part i) ∪ ⋃ l : {l : {k // n k = k} // l ≠ k},
        (⋃ i : {i // n i = k.1}, F.block i) ∩ ⋃ i : {i // n i = l.1.1}, F.block i) := by
  classical
  have := F.finite
  have := Fintype.ofFinite F.index
  let s : Finset F.index := Finset.univ.filter fun i => n i = k.1 ∧ i ≠ k.1
  have hs : ∀ i ∈ s, n i = k.1 ∧ i ≠ k.1 := fun i hi => (Finset.mem_filter.1 hi).2
  have hmoved : ∀ i ∈ s, n i ≠ i := fun i hi e => (hs i hi).2 (e.symm.trans (hs i hi).1)
  have hp : ∀ i ∈ s, (F.part k.1 ∩ F.part i).Nonempty := fun i hi => by
    rw [inter_comm, ← (hs i hi).1]
    exact h.touches i (hmoved i hi)
  have hD : ∀ i ∈ s, F.block k.1 ∩ F.block i ⊆
      ⋃ j : {j // j ≠ k.1}, F.block k.1 ∩ F.block j := fun i hi =>
    subset_iUnion (fun j : {j // j ≠ k.1} => F.block k.1 ∩ F.block j) ⟨i, (hs i hi).2⟩
  have hball := isBallPair_union_biUnion (F.isBallPair_block k.1) (s := s) (B := F.block)
    (S := fun i => F.part i ∪ ⋃ j : {j // j ≠ i}, F.block i ∩ F.block j)
    (D := fun i => F.block k.1 ∩ F.block i) (C := fun i => F.part k.1 ∩ F.part i)
    (fun i _ => F.isBallPair_block i)
    (fun i hi => F.isBallPair_cap _ _ (hs i hi).2.symm (hp i hi)) (fun i _ => rfl)
    (fun i hi => (hD i hi).trans subset_union_right)
    (fun i hi x hx => .inr (mem_iUnion.2 ⟨⟨k.1, (hs i hi).2.symm⟩, hx.2, hx.1⟩))
    (fun i hi j hj hij => F.disjoint_block i j hij
      (h.unique i (hmoved i hi) j hij.symm fun e => (hs j hj).2 (e.trans (hs i hi).1)))
  have hK : (F.block k.1 ∪ ⋃ i ∈ s, F.block i) = ⋃ i : {i // n i = k.1}, F.block i := by
    ext x
    simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop, s, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hx | ⟨i, ⟨hi, -⟩, hx⟩)
      exacts [⟨k.1, k.2, hx⟩, ⟨i, hi, hx⟩]
    · rintro ⟨i, hi, hx⟩
      by_cases e : i = k.1
      exacts [.inl (e ▸ hx), .inr ⟨i, ⟨hi, e⟩, hx⟩]
  rw [← hK]
  convert hball using 1
  ext x
  constructor
  · intro hx
    refine ⟨?_, fun hx' => ?_⟩
    · rcases hx with hx | hx
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
        by_cases e : i.1 = k.1
        · exact .inl ⟨e ▸ F.part_subset_block i.1 hxi, .inl (e ▸ hxi)⟩
        · exact .inr (mem_iUnion₂.2 ⟨i, by simp [s, i.2, e], F.part_subset_block i.1 hxi,
            .inl hxi⟩)
      · obtain ⟨l, hxk, hxl⟩ := mem_iUnion.1 hx
        have hl : l.1.1 ≠ k.1 := fun e => l.2 (Subtype.ext e)
        obtain ⟨i, hxi⟩ := mem_iUnion.1 (hK.subset hxk)
        obtain ⟨j, hxj⟩ := mem_iUnion.1 hxl
        obtain ⟨e, e'⟩ := h.fixed_of_mem i.2 j.2 hl.symm hxi hxj
        rw [e] at hxi
        rw [e'] at hxj
        exact .inl ⟨hxi, .inr (mem_iUnion.2 ⟨⟨l.1.1, hl⟩, hxi, hxj⟩)⟩
    · -- the joined caps are inside
      obtain ⟨i, hi, ⟨hxk, hxi⟩, hxC⟩ := mem_iUnion₂.1 hx'
      rcases hx with hx | hx
      · obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
        have hxR := F.part_subset j.1 hxj
        exact hxC ⟨(F.block_inter k.1).subset ⟨hxk, hxR⟩, (F.block_inter i).subset ⟨hxi, hxR⟩⟩
      · obtain ⟨l, -, hxl⟩ := mem_iUnion.1 hx
        obtain ⟨j, hxj⟩ := mem_iUnion.1 hxl
        exact (hs i hi).2
          (h.fixed_of_mem (hs i hi).1 j.2 (fun e => l.2 (Subtype.ext e.symm)) hxi hxj).1
  · rintro ⟨hx | hx, hn⟩
    · rcases hx with ⟨hxk, hx | hx⟩
      · exact .inl (mem_iUnion.2 ⟨⟨k.1, k.2⟩, hx⟩)
      · obtain ⟨j, -, hxj⟩ := mem_iUnion.1 hx
        by_cases e : n j.1 = k.1
        · refine .inl (mem_iUnion.2 ⟨⟨k.1, k.2⟩, by_contra fun hxp => hn ?_⟩)
          exact mem_iUnion₂.2 ⟨j, by simp [s, e, j.2], ⟨hxk, hxj⟩, fun hC => hxp hC.1⟩
        · exact .inr (mem_iUnion.2 ⟨⟨⟨n j.1, h.idem j.1⟩, fun e' => e (congrArg Subtype.val e')⟩,
            .inl hxk, mem_iUnion.2 ⟨⟨j.1, rfl⟩, hxj⟩⟩)
    · obtain ⟨i, hi, hxi, hx | hx⟩ := mem_iUnion₂.1 hx
      · exact .inl (mem_iUnion.2 ⟨⟨i, (hs i hi).1⟩, hx⟩)
      · obtain ⟨j, -, hxj⟩ := mem_iUnion.1 hx
        have hjk : j.1 = k.1 := by
          by_contra e
          by_cases e' : n j.1 = k.1
          · exact disjoint_left.1 (F.disjoint_block i j.1 j.2.symm (h.unique i (hmoved i hi) j.1
              j.2 fun e'' => e (e''.trans (hs i hi).1))) hxi hxj
          · exact (hs i hi).2 (h.fixed_of_mem (hs i hi).1 rfl (Ne.symm e') hxi hxj).1
        have hxk : x ∈ F.block k.1 := hjk ▸ hxj
        exact .inl (mem_iUnion.2 ⟨⟨k.1, k.2⟩, by_contra fun hxp =>
          hn (mem_iUnion₂.2 ⟨i, hi, ⟨hxk, hxi⟩, fun hC => hxp hC.1⟩)⟩)

/-- The filling with the parts sent by `n` joined to their targets. -/
noncomputable def absorb (F : BallFilling R side) {n : F.index → F.index} (h : F.Absorbs n) :
    BallFilling R fun b => ⋃ i : {i // F.colour (n i) = b}, F.part i where
  index := {k // n k = k}
  finite := have := F.finite; inferInstance
  colour k := F.colour k
  part k := ⋃ i : {i // n i = k.1}, F.part i
  block k := ⋃ i : {i // n i = k.1}, F.block i
  isClosed_part k := have := F.finite; isClosed_iUnion_of_finite fun i => F.isClosed_part i
  isConnected_part k := by
    have hp : ∀ i : {i // n i = k.1}, (F.part i ∩ F.part k.1).Nonempty := fun i => by
      by_cases e : n i.1 = i.1
      · rw [show i.1 = k.1 from e.symm.trans i.2, inter_self]
        exact (F.isConnected_part _).nonempty
      · simpa [i.2] using h.touches i.1 e
    obtain ⟨x, hx⟩ := (F.isConnected_part k.1).nonempty
    refine ⟨⟨x, mem_iUnion.2 ⟨⟨k.1, k.2⟩, hx⟩⟩, ?_⟩
    have : (⋃ i : {i // n i = k.1}, F.part i) = ⋃ i : {i // n i = k.1}, F.part i ∪ F.part k.1 :=
      subset_antisymm (iUnion_mono fun i => subset_union_left) (iUnion_subset fun i =>
        union_subset (subset_iUnion (fun i : {i // n i = k.1} => F.part i) i)
          (subset_iUnion_of_subset ⟨k.1, k.2⟩ subset_rfl))
    rw [this]
    exact isPreconnected_iUnion ⟨x, mem_iInter.2 fun i => .inr hx⟩ fun i =>
      ((F.isConnected_part i).union (hp i) (F.isConnected_part k.1)).isPreconnected
  disjoint_part k l hkl hc := disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun j =>
    disjoint_left.2 fun x hxi hxj => by
      obtain ⟨e, e'⟩ := h.fixed_of_mem i.2 j.2 (fun e => hkl (Subtype.ext e))
        (F.part_subset_block i.1 hxi) (F.part_subset_block j.1 hxj)
      rw [e] at hxi
      rw [e'] at hxj
      exact disjoint_left.1 (F.disjoint_part _ _ (fun e => hkl (Subtype.ext e)) hc) hxi hxj
  iUnion_part b := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨k, -, hk, i, hi, hx⟩
      exact ⟨i, hi ▸ hk, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨n i, h.idem i, hi, i, rfl, hx⟩
  block_inter k := by simp only [iUnion_inter, F.block_inter]
  isBallPair_block := h.isBallPair_joined
  isBallPair_cap k l hkl hne := by
    have hkl' : k.1 ≠ l.1 := fun e => hkl (Subtype.ext e)
    have hb : (⋃ i : {i // n i = k.1}, F.block i) ∩ (⋃ i : {i // n i = l.1}, F.block i) =
        F.block k.1 ∩ F.block l.1 := by
      refine subset_antisymm (fun x hx => ?_) fun x hx =>
        ⟨mem_iUnion.2 ⟨⟨k.1, k.2⟩, hx.1⟩, mem_iUnion.2 ⟨⟨l.1, l.2⟩, hx.2⟩⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx.1
      obtain ⟨j, hxj⟩ := mem_iUnion.1 hx.2
      obtain ⟨e, e'⟩ := h.fixed_of_mem i.2 j.2 hkl' hxi hxj
      exact ⟨e ▸ hxi, e' ▸ hxj⟩
    have hp : (⋃ i : {i // n i = k.1}, F.part i) ∩ (⋃ i : {i // n i = l.1}, F.part i) =
        F.part k.1 ∩ F.part l.1 := by
      refine subset_antisymm (fun x hx => ?_) fun x hx =>
        ⟨mem_iUnion.2 ⟨⟨k.1, k.2⟩, hx.1⟩, mem_iUnion.2 ⟨⟨l.1, l.2⟩, hx.2⟩⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx.1
      obtain ⟨j, hxj⟩ := mem_iUnion.1 hx.2
      obtain ⟨e, e'⟩ := h.fixed_of_mem i.2 j.2 hkl' (F.part_subset_block i.1 hxi)
        (F.part_subset_block j.1 hxj)
      exact ⟨e ▸ hxi, e' ▸ hxj⟩
    rw [hp] at hne
    rw [hb, hp]
    exact F.isBallPair_cap _ _ hkl' hne
  disjoint_block k l hkl hd := disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun j => by
    refine F.disjoint_block _ _ (fun e => hkl (Subtype.ext (i.2.symm.trans (e ▸ j.2)))) ?_
    exact (disjoint_iUnion_right.1 (disjoint_iUnion_left.1 hd i) j)
  iUnion_block := eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (F.iUnion_block.symm.subset (mem_univ x))
    exact mem_iUnion.2 ⟨⟨n i, h.idem i⟩, mem_iUnion.2 ⟨⟨i, rfl⟩, hi⟩⟩

/-- The balls over a side after absorbing are those over the parts sent to that side. -/
theorem solid_absorb (F : BallFilling R side) {n : F.index → F.index} (h : F.Absorbs n)
    (b : Bool) : (F.absorb h).solid b = ⋃ i : {i // F.colour (n i) = b}, F.block i := by
  ext x
  simp only [solid, absorb, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨k, -, hk, i, hi, hx⟩
    exact ⟨i, hi ▸ hk, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨n i, h.idem i, hi, i, rfl, hx⟩

end BallFilling

end NormalSurfaces
