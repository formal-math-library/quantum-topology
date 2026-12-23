import Canon.Other.Proofs.Lemmas.Manifold.ListedTetrahedra.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Rectangles
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex

/-!
# The sides of the blocks, cut at their corners

Every side of a block is cut at the corners of the blocks on it into segments between neighbouring
corners. A segment determines its block with the side, and a corner is on few blocks, so there
are at most sixteen segments for each block.

## Main results

* `Canon.RunTube.mem_corners`, `Canon.RunTube.mem_sideSegments`, `Canon.RunTube.mem_rimSegments`.
* `Canon.RunTube.exists_segment_through`: the segments cover a side.
* `Canon.RunTube.cornerNumber_lt_of_segment`: they are written in increasing numbers.
* `Canon.RunTube.length_blockTriangles_le`: their number.
-/

namespace Canon.RunTube

variable {R : List Run}

/-- A corner is a corner of some block. -/
theorem isCorner_iff {x y : ℤ} : isCorner R x y = true ↔
    ∃ B ∈ blocks R, (x = B.1 ∨ x = B.2.1) ∧ (y = B.2.2.1 ∨ y = B.2.2.2) := by
  simp [isCorner]

/-- The bounds of a block. -/
theorem block_bounds {B : Block} (hB : B ∈ blocks R) :
    -(boxRadius R : ℤ) ≤ B.1 ∧ B.1 < B.2.1 ∧ B.2.1 ≤ boxRadius R ∧
      -(boxRadius R : ℤ) ≤ B.2.2.1 ∧ B.2.2.1 < B.2.2.2 ∧ B.2.2.2 ≤ boxRadius R := by
  have h := mem_blocks.1 hB
  have h1 := h.lt_x
  have h2 := h.lt_y
  have e1 := h.inSquare B.1 B.2.2.1 le_rfl h1 le_rfl h2
  have e2 := h.inSquare (B.2.1 - 1) (B.2.2.2 - 1) (by omega) (by omega) (by omega) (by omega)
  unfold InSquare at e1 e2
  omega

/-- The listed corners are exactly the corners of blocks. -/
theorem mem_corners {p : ℤ × ℤ} : p ∈ corners R ↔
    ∃ B ∈ blocks R, (p.1 = B.1 ∨ p.1 = B.2.1) ∧ (p.2 = B.2.2.1 ∨ p.2 = B.2.2.2) := by
  obtain ⟨x, y⟩ := p
  simp only [corners, List.mem_flatMap, List.mem_map, List.mem_filter, isCorner_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x, -, y, ⟨-, h⟩, rfl, rfl⟩
    exact h
  · rintro ⟨B, hB, hx, hy⟩
    have := block_bounds hB
    exact ⟨x, mem_planes.2 (by omega), y, ⟨mem_planes.2 (by omega), B, hB, hx, hy⟩, rfl, rfl⟩

/-- The corners are listed in lexicographic order. -/
theorem pairwise_corners (R : List Run) :
    (corners R).Pairwise fun p q => toLex p < toLex q := by
  have hp : (planes R).Pairwise (· < ·) := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => ?_)
    omega
  refine List.pairwise_flatMap.2 ⟨fun x _ => List.pairwise_map.2 ((hp.filter _).imp fun h => ?_),
    hp.imp fun h p hp q hq => ?_⟩
  · exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, h⟩)
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
    exact Prod.Lex.toLex_lt_toLex.2 (.inl h)

/-- The corners are listed once each. -/
theorem nodup_corners (R : List Run) : (corners R).Nodup :=
  (pairwise_corners R).imp fun h e => h.ne (congrArg toLex e)

/-- Two numbers `x < x'` name neighbouring corners on a line from `lo` to `hi`. -/
structure IsStep (R : List Run) (vertical : Bool) (h lo hi x x' : ℤ) : Prop where
  lo_le : lo ≤ x
  lt : x < x'
  le_hi : x' ≤ hi
  left_mem : linePoint vertical h x ∈ corners R
  right_mem : linePoint vertical h x' ∈ corners R
  no_between : ∀ z, x < z → z < x' → linePoint vertical h z ∉ corners R

/-- Line points of corners are numbered by planes. -/
theorem mem_planes_of_linePoint {vertical : Bool} {h x : ℤ}
    (hx : linePoint vertical h x ∈ corners R) : x ∈ planes R := by
  obtain ⟨B, hB, h1, h2⟩ := mem_corners.1 hx
  have := block_bounds hB
  cases vertical <;> simp [linePoint] at h1 h2 <;> exact mem_planes.2 (by omega)

/-- The segments of a line are its steps. -/
theorem mem_sideSegments {vertical : Bool} {h lo hi : ℤ} {s : (ℤ × ℤ) × (ℤ × ℤ)} :
    s ∈ sideSegments R vertical h lo hi ↔
      ∃ x x', IsStep R vertical h lo hi x x' ∧
        s = (linePoint vertical h x, linePoint vertical h x') := by
  simp only [sideSegments, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨x, -, x', ⟨-, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, rfl⟩
    refine ⟨x, x', ⟨h1, h2, h3, h4, h5, fun z hz hz' hc => ?_⟩, rfl⟩
    rcases h6 z (mem_planes_of_linePoint hc) with hh | hh
    · omega
    · simp [hc] at hh
  · rintro ⟨x, x', ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
    refine ⟨x, mem_planes_of_linePoint h4, x', ⟨mem_planes_of_linePoint h5,
      ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, fun z _ => ?_⟩, rfl⟩
    by_cases hz : x < z ∧ z < x'
    · exact .inr (by simpa using h6 z hz.1 hz.2)
    · exact .inl (by omega)

/-- The end of a line is known by its number. -/
theorem linePoint_injective (vertical : Bool) (h : ℤ) :
    Function.Injective (linePoint vertical h) := fun x x' e => by
  cases vertical <;> simpa [linePoint] using e

/-- The segments of a line are listed once each. -/
theorem nodup_sideSegments (R : List Run) (vertical : Bool) (h lo hi : ℤ) :
    (sideSegments R vertical h lo hi).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => ((nodup_planes R).filter _).map fun z z' e =>
    linePoint_injective _ _ (Prod.mk.inj e).2, (nodup_planes R).imp fun hne => ?_⟩
  refine List.disjoint_left.2 fun s hs hs' => hne ?_
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs
  obtain ⟨_, -, e⟩ := List.mem_map.1 hs'
  exact linePoint_injective _ _ (Prod.mk.inj e).1.symm

/-- A step is known by its lesser end. -/
theorem IsStep.right_eq {vertical : Bool} {h lo hi lo' hi' x x' x'' : ℤ}
    (s : IsStep R vertical h lo hi x x') (t : IsStep R vertical h lo' hi' x x'') : x' = x'' := by
  rcases lt_trichotomy x' x'' with e | e | e
  · exact absurd s.right_mem (t.no_between _ s.lt e)
  · exact e
  · exact absurd t.right_mem (s.no_between _ t.lt e)

/-- The steps on a side from a corner to a corner cover it. -/
theorem exists_segment_through {vertical : Bool} {h lo hi : ℤ} (hlt : lo < hi)
    (hlo : linePoint vertical h lo ∈ corners R) (hhi : linePoint vertical h hi ∈ corners R)
    {e : ℝ} (he : (lo : ℝ) ≤ e) (he' : e ≤ hi) :
    ∃ x x', IsStep R vertical h lo hi x x' ∧ (x : ℝ) ≤ e ∧ e ≤ x' := by
  classical
  set A := (Finset.Ico lo hi).filter fun x => linePoint vertical h x ∈ corners R ∧ (x : ℝ) ≤ e
  have hA : A.Nonempty := ⟨lo, by simp [A, hlt, hlo, he]⟩
  obtain ⟨hx, hxc, hxe⟩ : A.max' hA ∈ Finset.Ico lo hi ∧ linePoint vertical h (A.max' hA) ∈
      corners R ∧ (A.max' hA : ℝ) ≤ e := by simpa [A] using A.max'_mem hA
  set x := A.max' hA
  set A' := (Finset.Ioc x hi).filter fun z => linePoint vertical h z ∈ corners R
  rw [Finset.mem_Ico] at hx
  have hA' : A'.Nonempty := ⟨hi, by simp [A', hx.2, hhi]⟩
  obtain ⟨⟨hx1, hx2⟩, hx'c⟩ : (x < A'.min' hA' ∧ A'.min' hA' ≤ hi) ∧
      linePoint vertical h (A'.min' hA') ∈ corners R := by simpa [A'] using A'.min'_mem hA'
  refine ⟨x, A'.min' hA', ⟨hx.1, hx1, hx2, hxc, hx'c, fun z h1 h2 hz => ?_⟩, hxe, ?_⟩
  · exact not_le.2 h2 (A'.min'_le z (by simp [A', h1, hz]; omega))
  · by_contra hcon
    push Not at hcon
    rcases hx2.lt_or_eq with hlt' | heq
    · exact not_le.2 hx1 (A.le_max' _
        (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hlt'⟩, hx'c, hcon.le⟩))
    · rw [heq] at hcon
      linarith

/-- The ends of a side of a block and the line it is on. -/
def blockSides (B : Block) : List (Bool × ℤ × ℤ × ℤ) :=
  [(false, B.2.2.1, B.1, B.2.1), (false, B.2.2.2, B.1, B.2.1), (true, B.1, B.2.2.1, B.2.2.2),
    (true, B.2.1, B.2.2.1, B.2.2.2)]

/-- The rim of a rectangle is made of the steps of its four sides. -/
theorem mem_rimSegments {B : Block} {s : (ℤ × ℤ) × (ℤ × ℤ)} :
    s ∈ rimSegments R B ↔ ∃ S ∈ blockSides B, s ∈ sideSegments R S.1 S.2.1 S.2.2.1 S.2.2.2 := by
  simp [rimSegments, blockSides]

/-- A side of a block goes from a corner to a corner. -/
theorem side_ends {B : Block} (hB : B ∈ blocks R) {S : Bool × ℤ × ℤ × ℤ}
    (hS : S ∈ blockSides B) :
    linePoint S.1 S.2.1 S.2.2.1 ∈ corners R ∧ linePoint S.1 S.2.1 S.2.2.2 ∈ corners R ∧
      S.2.2.1 < S.2.2.2 := by
  have := block_bounds hB
  simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl <;>
    exact ⟨mem_corners.2 ⟨B, hB, by simp [linePoint]⟩, mem_corners.2 ⟨B, hB, by simp [linePoint]⟩,
      by simp only; omega⟩

/-- A segment is written in increasing numbers. -/
theorem cornerNumber_lt_of_segment {vertical : Bool} {h lo hi x x' : ℤ}
    (s : IsStep R vertical h lo hi x x') :
    (blocks R).length ≤ cornerNumber R (linePoint vertical h x) ∧
      cornerNumber R (linePoint vertical h x) < cornerNumber R (linePoint vertical h x') ∧
      cornerNumber R (linePoint vertical h x') < (blocks R).length + (corners R).length := by
  refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _,
    Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 s.right_mem) _⟩
  have hlex : toLex (linePoint vertical h x) < toLex (linePoint vertical h x') := by
    cases vertical
    · exact Prod.Lex.toLex_lt_toLex.2 (.inl s.lt)
    · exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, s.lt⟩)
  exact idxOf_lt_idxOf (pairwise_corners R) s.left_mem s.right_mem
    (fun e => hlex.ne (congrArg toLex e)) (lt_asymm hlex)

/-- There are at most four corners for each block. -/
theorem length_corners_le (R : List Run) : (corners R).length ≤ 4 * (blocks R).length := by
  have h : (corners R).toFinset ⊆ ((blocks R).flatMap fun B =>
      [(B.1, B.2.2.1), (B.1, B.2.2.2), (B.2.1, B.2.2.1), (B.2.1, B.2.2.2)]).toFinset := by
    intro p hp
    obtain ⟨B, hB, hx, hy⟩ := mem_corners.1 (List.mem_toFinset.1 hp)
    refine List.mem_toFinset.2 (List.mem_flatMap.2 ⟨B, hB, ?_⟩)
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [Prod.ext_iff, hx, hy]
  have := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (nodup_corners R), List.length_flatMap] at this
  simpa [mul_comm] using this

/-- The segments of one of the sides over all blocks are at most as many as the corners, since
the lesser end shows the block. -/
theorem sum_length_side_le (vertical : Bool) (line lo hi : Block → ℤ)
    (hblock : ∀ B ∈ blocks R, ∀ B' ∈ blocks R, ∀ x, lo B ≤ x → x < hi B → lo B' ≤ x → x < hi B' →
      line B = line B' → B = B') :
    ((blocks R).map fun B =>
      (sideSegments R vertical (line B) (lo B) (hi B)).length).sum ≤ (corners R).length := by
  classical
  let l := (blocks R).flatMap fun B =>
    (sideSegments R vertical (line B) (lo B) (hi B)).map Prod.fst
  have hmem : ∀ B, ∀ p ∈ (sideSegments R vertical (line B) (lo B) (hi B)).map Prod.fst,
      ∃ x x', IsStep R vertical (line B) (lo B) (hi B) x x' ∧
        p = linePoint vertical (line B) x := fun B p hp => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨x, x', h, rfl⟩ := mem_sideSegments.1 hs
    exact ⟨x, x', h, rfl⟩
  have hnd : l.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun B _ => (nodup_sideSegments _ _ _ _ _).map_on
      fun s hs t ht e => ?_, (nodup_blocks R).imp_of_mem fun hB hB' hne =>
        List.disjoint_left.2 fun p hp hp' => hne ?_⟩
    · obtain ⟨x, x', h, rfl⟩ := mem_sideSegments.1 hs
      obtain ⟨y, y', h', rfl⟩ := mem_sideSegments.1 ht
      obtain rfl := linePoint_injective _ _ e
      rw [h.right_eq h']
    · obtain ⟨x, x', h, rfl⟩ := hmem _ p hp
      obtain ⟨y, y', h', e⟩ := hmem _ (linePoint vertical _ x) hp'
      have e₁ : x = y := by cases vertical <;> simp [linePoint] at e <;> tauto
      subst e₁
      refine hblock _ hB _ hB' x h.lo_le (h.lt.trans_le h.le_hi) h'.lo_le
        (h'.lt.trans_le h'.le_hi) ?_
      cases vertical <;> simp [linePoint] at e <;> exact e
  have hsub : l.toFinset ⊆ (corners R).toFinset := fun p hp => by
    obtain ⟨B, -, hp⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
    obtain ⟨x, x', h, rfl⟩ := hmem B p hp
    exact List.mem_toFinset.2 h.left_mem
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (nodup_corners R),
    List.length_flatMap] at this
  simpa using this

/-- There are at most sixteen triangles for each block. -/
theorem length_blockTriangles_le (R : List Run) :
    ((blocks R).map fun B => (blockTriangles R B).length).sum ≤ 16 * (blocks R).length := by
  have hc : ∀ B ∈ blocks R, ∀ B' ∈ blocks R, ∀ x y, B.1 ≤ x → x < B.2.1 → B.2.2.1 ≤ y →
      y < B.2.2.2 → B'.1 ≤ x → x < B'.2.1 → B'.2.2.1 ≤ y → y < B'.2.2.2 → B = B' :=
    fun B hB B' hB' x y => block_eq_of_cell hB hB'
  have h1 := sum_length_side_le (R := R) false (fun B => B.2.2.1) (fun B => B.1) (fun B => B.2.1)
    fun B hB B' hB' x a b a' b' (e : B.2.2.1 = B'.2.2.1) => hc B hB B' hB' x B.2.2.1 a b le_rfl
      (block_bounds hB).2.2.2.2.1 a' b' e.ge (e ▸ (block_bounds hB').2.2.2.2.1)
  have h2 := sum_length_side_le (R := R) false (fun B => B.2.2.2) (fun B => B.1) (fun B => B.2.1)
    fun B hB B' hB' x a b a' b' (e : B.2.2.2 = B'.2.2.2) => hc B hB B' hB' x (B.2.2.2 - 1) a b
      (by have := block_bounds hB; omega) (by omega) a' b'
      (by have := block_bounds hB'; omega) (by omega)
  have h3 := sum_length_side_le (R := R) true (fun B => B.1) (fun B => B.2.2.1) (fun B => B.2.2.2)
    fun B hB B' hB' y a b a' b' (e : B.1 = B'.1) => hc B hB B' hB' B.1 y le_rfl
      (block_bounds hB).2.1 a b e.ge (e ▸ (block_bounds hB').2.1) a' b'
  have h4 := sum_length_side_le (R := R) true (fun B => B.2.1) (fun B => B.2.2.1) (fun B => B.2.2.2)
    fun B hB B' hB' y a b a' b' (e : B.2.1 = B'.2.1) => hc B hB B' hB' (B.2.1 - 1) y
      (by have := block_bounds hB; omega) (by omega) a b
      (by have := block_bounds hB'; omega) (by omega) a' b'
  have hlen : ((blocks R).map fun B => (blockTriangles R B).length).sum =
      ((blocks R).map fun B => (sideSegments R false B.2.2.1 B.1 B.2.1).length).sum +
      ((blocks R).map fun B => (sideSegments R false B.2.2.2 B.1 B.2.1).length).sum +
      ((blocks R).map fun B => (sideSegments R true B.1 B.2.2.1 B.2.2.2).length).sum +
      ((blocks R).map fun B => (sideSegments R true B.2.1 B.2.2.1 B.2.2.2).length).sum := by
    simp only [blockTriangles, rimSegments, List.length_map, List.length_append]
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_add]
  have := length_corners_le R
  omega

/-- The rim of the square is a part of the rims of the blocks along it. -/
theorem exists_block_of_squareRim {S : Bool × ℤ × ℤ × ℤ}
    (hS : S ∈ blockSides (-(boxRadius R : ℤ), (boxRadius R : ℤ), -(boxRadius R : ℤ),
      (boxRadius R : ℤ))) {x x' : ℤ} (s : IsStep R S.1 S.2.1 S.2.2.1 S.2.2.2 x x') :
    ∃ B ∈ blocks R, (linePoint S.1 S.2.1 x, linePoint S.1 S.2.1 x') ∈ rimSegments R B := by
  have h1 := s.lo_le
  have h2 := s.lt
  have h3 := s.le_hi
  have h4 : 4 ≤ boxRadius R := Nat.le_add_left 4 _
  simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
  have fin : ∀ B ∈ blocks R, ∀ S' ∈ blockSides B, S'.1 = S.1 → S'.2.1 = S.2.1 →
      S'.2.2.1 ≤ x → x < S'.2.2.2 →
      ∃ B ∈ blocks R, (linePoint S.1 S.2.1 x, linePoint S.1 S.2.1 x') ∈ rimSegments R B := by
    intro B hB S' hS' e1 e2 hlo hhi
    have he := (side_ends hB hS').2.1
    rw [e1, e2] at he
    have hx' : x' ≤ S'.2.2.2 := le_of_not_gt fun h => s.no_between _ hhi h he
    exact ⟨B, hB, mem_rimSegments.2 ⟨S', hS', mem_sideSegments.2
      ⟨x, x', by rw [e1, e2]; exact ⟨hlo, s.lt, hx', s.left_mem, s.right_mem, s.no_between⟩,
        by rw [e1, e2]⟩⟩⟩
  rcases hS with rfl | rfl | rfl | rfl <;> simp only at h1 h3
  · obtain ⟨B, hB, hB1, hB2, hB3, hB4⟩ :=
      exists_block_of_cell (R := R) (x := x) (y := -(boxRadius R : ℤ)) ⟨by omega, by omega,
        by omega, by omega⟩
    have := block_bounds hB
    exact fin B hB (false, B.2.2.1, B.1, B.2.1) (by simp [blockSides]) rfl (by simp; omega) hB1 hB2
  · obtain ⟨B, hB, hB1, hB2, hB3, hB4⟩ :=
      exists_block_of_cell (R := R) (x := x) (y := (boxRadius R : ℤ) - 1) ⟨by omega, by omega,
        by omega, by omega⟩
    have := block_bounds hB
    exact fin B hB (false, B.2.2.2, B.1, B.2.1) (by simp [blockSides]) rfl (by simp; omega) hB1 hB2
  · obtain ⟨B, hB, hB1, hB2, hB3, hB4⟩ :=
      exists_block_of_cell (R := R) (y := x) (x := -(boxRadius R : ℤ)) ⟨by omega, by omega,
        by omega, by omega⟩
    have := block_bounds hB
    exact fin B hB (true, B.1, B.2.2.1, B.2.2.2) (by simp [blockSides]) rfl (by simp; omega) hB3 hB4
  · obtain ⟨B, hB, hB1, hB2, hB3, hB4⟩ :=
      exists_block_of_cell (R := R) (y := x) (x := (boxRadius R : ℤ) - 1) ⟨by omega, by omega,
        by omega, by omega⟩
    have := block_bounds hB
    exact fin B hB (true, B.2.1, B.2.2.1, B.2.2.2) (by simp [blockSides]) rfl (by simp; omega) hB3
      hB4

/-- The corners of the square are corners of blocks. -/
theorem squareCorner_mem {x y : ℤ} (hx : x = -(boxRadius R : ℤ) ∨ x = boxRadius R)
    (hy : y = -(boxRadius R : ℤ) ∨ y = boxRadius R) : (x, y) ∈ corners R := by
  have h4 : 4 ≤ boxRadius R := Nat.le_add_left 4 _
  obtain ⟨B, hB, h1, h2, h3, h5⟩ := exists_block_of_cell (R := R)
    (x := min x ((boxRadius R : ℤ) - 1)) (y := min y ((boxRadius R : ℤ) - 1))
    ⟨by omega, by omega, by omega, by omega⟩
  have := block_bounds hB
  exact mem_corners.2 ⟨B, hB, by simp; omega, by simp; omega⟩

/-- The segments round the square are at most as many as the corners, four times. -/
theorem length_squareRim_le (R : List Run) :
    (rimSegments R (-(boxRadius R : ℤ), (boxRadius R : ℤ), -(boxRadius R : ℤ),
      (boxRadius R : ℤ))).length ≤ 4 * (corners R).length := by
  have key : ∀ v h lo hi, (sideSegments R v h lo hi).length ≤ (corners R).length := by
    intro v h lo hi
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup (l := corners R)
      (nodup_corners R), ← List.toFinset_card_of_nodup ((nodup_sideSegments R v h lo hi).map_on
        fun s hs t ht e => ?_)]
    · refine Finset.card_le_card fun p hp => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      obtain ⟨x, x', hs', rfl⟩ := mem_sideSegments.1 hs
      exact List.mem_toFinset.2 hs'.left_mem
    · obtain ⟨x, x', hs', rfl⟩ := mem_sideSegments.1 hs
      obtain ⟨y, y', ht', rfl⟩ := mem_sideSegments.1 ht
      obtain rfl := linePoint_injective _ _ e
      rw [hs'.right_eq ht']
  simp only [rimSegments, List.length_append]
  have := key false (-(boxRadius R : ℤ)) (-(boxRadius R : ℤ)) (boxRadius R)
  have := key false (boxRadius R) (-(boxRadius R : ℤ)) (boxRadius R)
  have := key true (-(boxRadius R : ℤ)) (-(boxRadius R : ℤ)) (boxRadius R)
  have := key true (boxRadius R) (-(boxRadius R : ℤ)) (boxRadius R)
  omega

end Canon.RunTube
