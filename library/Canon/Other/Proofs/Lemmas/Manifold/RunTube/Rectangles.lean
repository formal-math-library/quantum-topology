import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Cells
import Mathlib.Data.Finset.Card

/-!
# The blocks of cells of one profile

The blocks of the square about a tube of runs cut it into rectangles, each of one profile, and
their number is bounded by the number of pairs of runs with meeting shadows: the first row of a
block has, on its lower side, a point at which the four profiles are equal neither along rows nor
along columns, and such a point is a crossing of the sides of two meeting shadows.

## Main results

* `Canon.RunTube.exists_block_of_cell`, `Canon.RunTube.block_eq_of_cell`: the blocks partition
  the cells of the square.
* `Canon.RunTube.cellInTube_eq_of_block`: membership in the tube is constant on a block.
* `Canon.RunTube.length_blocks_le`: their number is linear in the meeting pairs.
-/

namespace Canon.RunTube

variable {R : List Run}

/-- The planes of the cube are the integers up to its radius. -/
theorem mem_planes {x : ℤ} : x ∈ planes R ↔ -(boxRadius R : ℤ) ≤ x ∧ x ≤ boxRadius R := by
  simp only [planes, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨m, hm, rfl⟩; omega, fun h => ⟨(x + boxRadius R).toNat, by omega, by omega⟩⟩

/-- The planes are listed once each. -/
theorem nodup_planes (R : List Run) : (planes R).Nodup :=
  List.nodup_range.map fun m n h => by simpa using h

/-- The cells of the square. -/
def InSquare (R : List Run) (i j : ℤ) : Prop :=
  -(boxRadius R : ℤ) ≤ i ∧ i < boxRadius R ∧ -(boxRadius R : ℤ) ≤ j ∧ j < boxRadius R

/-- Outside the square the profile is empty, inside it is not. -/
theorem cellProfile_ne_nil_iff {i j : ℤ} : cellProfile R i j ≠ [] ↔ InSquare R i j := by
  unfold cellProfile InSquare
  split_ifs with h <;> simp [h]

/-- Equal profiles in the square mean equal membership at every level. -/
theorem cellInTube_eq_of_profile {i j i' j' : ℤ} (h : InSquare R i j)
    (he : cellProfile R i j = cellProfile R i' j') {k : ℕ} (hk : k < 7) :
    cellInTube R i j ((levels R).getD k 0) = cellInTube R i' j' ((levels R).getD k 0) := by
  have h' : InSquare R i' j' := cellProfile_ne_nil_iff.1 (he ▸ cellProfile_ne_nil_iff.2 h)
  unfold cellProfile InSquare at *
  rw [if_pos h, if_pos h'] at he
  exact List.map_inj_left.1 he k (List.mem_range.2 hk)

/-- The interval `[a, b)` is a maximal one of profile `p` in the row `y`. -/
def IsSpanOf (R : List Run) (a b y : ℤ) (p : List Bool) : Prop :=
  (∀ x, a ≤ x → x < b → cellProfile R x y = p) ∧ cellProfile R (a - 1) y ≠ p ∧
    cellProfile R b y ≠ p

/-- The decided form of a span between planes of the cube. -/
theorem isSpan_iff {a b y : ℤ} {p : List Bool} (ha : a ∈ planes R) (hb : b ∈ planes R) :
    isSpan R a b y p = true ↔ IsSpanOf R a b y p := by
  rw [mem_planes] at ha hb
  simp only [isSpan, IsSpanOf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq, mem_planes,
    beq_eq_false_iff_ne, ne_eq, and_assoc]
  refine and_congr_left fun _ => ⟨fun h x h1 h2 => ?_, fun h x _ => ?_⟩
  · exact (h x ⟨by omega, by omega⟩).resolve_left (by omega)
  · by_cases hx : a ≤ x ∧ x < b
    · exact .inr (h x hx.1 hx.2)
    · exact .inl (by omega)

/-- A block of the square, in prose form. -/
structure IsBlockOf (R : List Run) (B : Block) : Prop where
  lt_x : B.1 < B.2.1
  lt_y : B.2.2.1 < B.2.2.2
  inSquare : ∀ x y, B.1 ≤ x → x < B.2.1 → B.2.2.1 ≤ y → y < B.2.2.2 → InSquare R x y
  span : ∀ y, B.2.2.1 ≤ y → y < B.2.2.2 →
    IsSpanOf R B.1 B.2.1 y (cellProfile R B.1 B.2.2.1)
  not_below : ¬IsSpanOf R B.1 B.2.1 (B.2.2.1 - 1) (cellProfile R B.1 B.2.2.1)
  not_above : ¬IsSpanOf R B.1 B.2.1 B.2.2.2 (cellProfile R B.1 B.2.2.1)

/-- The listed blocks are exactly the blocks of the square. -/
theorem mem_blocks {B : Block} : B ∈ blocks R ↔ IsBlockOf R B := by
  obtain ⟨a, b, c, d⟩ := B
  have hl : (a, b, c, d) ∈ blocks R ↔
      a ∈ planes R ∧ b ∈ planes R ∧ c ∈ planes R ∧ d ∈ planes R ∧ isBlock R a b c d = true := by
    simp [blocks, List.mem_flatMap]
  rw [hl]
  constructor
  · rintro ⟨ha, hb, hc, hd, h⟩
    simp only [isBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨hab, hcd⟩, hrows⟩, hlo⟩, hhi⟩ := h
    have hne : cellProfile R a c ≠ [] := cellProfile_ne_nil_iff.2 (by
      rw [mem_planes] at ha hb hc hd; exact ⟨ha.1, by omega, hc.1, by omega⟩)
    have hspan : ∀ y, c ≤ y → y < d → IsSpanOf R a b y (cellProfile R a c) := fun y h1 h2 => by
      refine (isSpan_iff ha hb).1 ((hrows y ?_).resolve_left (by omega))
      rw [mem_planes] at hc hd ⊢; omega
    exact ⟨hab, hcd, fun x y hx hx' hy hy' => cellProfile_ne_nil_iff.1
      ((hspan y hy hy').1 x hx hx' ▸ hne), hspan,
      fun h => by simp [(isSpan_iff ha hb).2 h] at hlo,
      fun h => by simp [(isSpan_iff ha hb).2 h] at hhi⟩
  · rintro ⟨hab, hcd, hin, hspan, hlo, hhi⟩
    simp only at hab hcd hin hspan hlo hhi
    have e1 := hin a c le_rfl hab le_rfl hcd
    have e2 := hin (b - 1) (d - 1) (by omega) (by omega) (by omega) (by omega)
    unfold InSquare at e1 e2
    have ha : a ∈ planes R := mem_planes.2 (by omega)
    have hb : b ∈ planes R := mem_planes.2 (by omega)
    refine ⟨ha, hb, mem_planes.2 (by omega), mem_planes.2 (by omega), ?_⟩
    simp only [isBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨hab, hcd⟩, fun y _ => ?_⟩, ?_⟩, ?_⟩
    · by_cases hy : c ≤ y ∧ y < d
      · exact .inr ((isSpan_iff ha hb).2 (hspan y hy.1 hy.2))
      · exact .inl (by omega)
    · exact Bool.eq_false_iff.2 fun h => hlo ((isSpan_iff ha hb).1 h)
    · exact Bool.eq_false_iff.2 fun h => hhi ((isSpan_iff ha hb).1 h)

/-- The blocks are listed once each. -/
theorem nodup_blocks (R : List Run) : (blocks R).Nodup := by
  have hp := nodup_planes R
  refine List.nodup_flatMap.2 ⟨fun a _ => List.nodup_flatMap.2 ⟨fun b _ => List.nodup_flatMap.2
    ⟨fun c _ => (hp.filter _).map fun d d' h => by simpa using h, ?_⟩, ?_⟩, ?_⟩
  all_goals
    refine hp.imp fun hne => List.disjoint_left.2 fun B h h' => hne ?_
    simp [List.mem_flatMap] at h h'
    grind

/-- Membership in the tube is constant on a block. -/
theorem cellInTube_eq_of_block {B : Block} (hB : B ∈ blocks R) {x y : ℤ} (hx : B.1 ≤ x)
    (hx' : x < B.2.1) (hy : B.2.2.1 ≤ y) (hy' : y < B.2.2.2) {k : ℕ} (hk : k < 7) :
    cellInTube R x y ((levels R).getD k 0) =
      cellInTube R B.1 B.2.2.1 ((levels R).getD k 0) := by
  have h := mem_blocks.1 hB
  exact cellInTube_eq_of_profile (h.inSquare x y hx hx' hy hy') ((h.span y hy hy').1 x hx hx') hk

/-- A set of integers held in `[lo, hi)` has a maximal interval about each of its points. -/
theorem exists_maximal_interval {P : ℤ → Prop} {lo hi x : ℤ} (hx : P x)
    (hP : ∀ z, P z → lo ≤ z ∧ z < hi) :
    ∃ a b, a ≤ x ∧ x < b ∧ (∀ z, a ≤ z → z < b → P z) ∧ ¬P (a - 1) ∧ ¬P b := by
  classical
  have hl : ∃ n : ℕ, ¬P (x - n - 1) := ⟨(x - lo).toNat, fun h => by have := hP _ h; omega⟩
  have hu : ∃ n : ℕ, ¬P (x + n + 1) := ⟨(hi - x).toNat, fun h => by have := hP _ h; omega⟩
  refine ⟨x - Nat.find hl, x + Nat.find hu + 1, by omega, by omega, fun z h1 h2 => ?_,
    Nat.find_spec hl, Nat.find_spec hu⟩
  rcases lt_trichotomy z x with h | rfl | h
  · have := Nat.find_min hl (m := (x - z - 1).toNat) (by omega)
    rwa [not_not, show x - ((x - z - 1).toNat : ℤ) - 1 = z by omega] at this
  · exact hx
  · have := Nat.find_min hu (m := (z - x - 1).toNat) (by omega)
    rwa [not_not, show x + ((z - x - 1).toNat : ℤ) + 1 = z by omega] at this

/-- Every cell of the square is in a block. -/
theorem exists_block_of_cell {x y : ℤ} (h : InSquare R x y) :
    ∃ B ∈ blocks R, B.1 ≤ x ∧ x < B.2.1 ∧ B.2.2.1 ≤ y ∧ y < B.2.2.2 := by
  set p := cellProfile R x y
  have hp : p ≠ [] := cellProfile_ne_nil_iff.2 h
  have hin : ∀ {u v}, cellProfile R u v = p → InSquare R u v := fun e =>
    cellProfile_ne_nil_iff.1 (e ▸ hp)
  obtain ⟨a, b, hax, hxb, hrow, hla, hlb⟩ :=
    exists_maximal_interval (P := fun u => cellProfile R u y = p) (x := x) rfl
      fun z hz => ⟨(hin hz).1, (hin hz).2.1⟩
  obtain ⟨c, d, hcy, hyd, hcol, hlc, hld⟩ :=
    exists_maximal_interval (P := fun v => IsSpanOf R a b v p) (x := y) ⟨hrow, hla, hlb⟩
      fun z hz => ⟨(hin (hz.1 x hax hxb)).2.2.1, (hin (hz.1 x hax hxb)).2.2.2⟩
  have hac : cellProfile R a c = p :=
    (hcol c le_rfl (by omega)).1 a le_rfl (by omega)
  exact ⟨(a, b, c, d), mem_blocks.2 ⟨(hax.trans_lt hxb), (hcy.trans_lt hyd),
    fun u v h1 h2 h3 h4 => hin ((hcol v h3 h4).1 u h1 h2), hac ▸ hcol, hac ▸ hlc, hac ▸ hld⟩,
    hax, hxb, hcy, hyd⟩

/-- Spans of one profile with a common cell are equal. -/
theorem IsSpanOf.eq {a b a' b' x y : ℤ} {p : List Bool} (h : IsSpanOf R a b y p)
    (h' : IsSpanOf R a' b' y p) (hx : a ≤ x) (hx' : x < b) (hx₁ : a' ≤ x) (hx₁' : x < b') :
    a = a' ∧ b = b' := by
  constructor <;> by_contra hne <;> rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.2.1 (h.1 _ (by omega) (by omega))
  · exact h.2.1 (h'.1 _ (by omega) (by omega))
  · exact h.2.2 (h'.1 _ (by omega) (by omega))
  · exact h'.2.2 (h.1 _ (by omega) (by omega))

/-- Two blocks with a common cell are equal. -/
theorem block_eq_of_cell {B B' : Block} (hB : B ∈ blocks R) (hB' : B' ∈ blocks R) {x y : ℤ}
    (h1 : B.1 ≤ x) (h2 : x < B.2.1) (h3 : B.2.2.1 ≤ y) (h4 : y < B.2.2.2)
    (h1' : B'.1 ≤ x) (h2' : x < B'.2.1) (h3' : B'.2.2.1 ≤ y) (h4' : y < B'.2.2.2) : B = B' := by
  obtain ⟨a, b, c, d⟩ := B
  obtain ⟨a', b', c', d'⟩ := B'
  have k := mem_blocks.1 hB
  have k' := mem_blocks.1 hB'
  have hp : cellProfile R a c = cellProfile R a' c' :=
    ((k.span y h3 h4).1 x h1 h2).symm.trans ((k'.span y h3' h4').1 x h1' h2')
  obtain ⟨rfl, rfl⟩ := (k.span y h3 h4).eq (hp ▸ k'.span y h3' h4') h1 h2 h1' h2'
  simp only at h1 h2 h3 h4 h1' h2' h3' h4' hp
  have hc : c = c' := by
    rcases lt_trichotomy c c' with h | h | h
    · exact absurd (hp ▸ k.span (c' - 1) (by simp; omega) (by simp; omega)) k'.not_below
    · exact h
    · exact absurd (hp ▸ k'.span (c - 1) (by simp; omega) (by simp; omega)) k.not_below
  have hd : d = d' := by
    rcases lt_trichotomy d d' with h | h | h
    · exact absurd (hp ▸ k'.span d (by simp; omega) (by simp; omega)) k.not_above
    · exact h
    · exact absurd (hp ▸ k.span d' (by simp; omega) (by simp; omega)) k'.not_above
  rw [hc, hd]

/-- A point at which the four profiles are equal neither along both rows nor along both
columns. -/
def IsTurn (R : List Run) (x y : ℤ) : Prop :=
  ¬(cellProfile R (x - 1) y = cellProfile R x y ∧
      cellProfile R (x - 1) (y - 1) = cellProfile R x (y - 1)) ∧
    ¬(cellProfile R (x - 1) (y - 1) = cellProfile R (x - 1) y ∧
      cellProfile R x (y - 1) = cellProfile R x y)

/-- The lower side of a block has a turn. -/
theorem exists_turn_of_block {B : Block} (hB : B ∈ blocks R) :
    ∃ x, B.1 ≤ x ∧ x ≤ B.2.1 ∧ IsTurn R x B.2.2.1 := by
  obtain ⟨a, b, c, d⟩ := B
  have k := mem_blocks.1 hB
  obtain ⟨hrow, hla, hlb⟩ := k.span c le_rfl k.lt_y
  have hab : a < b := k.lt_x
  simp only at hrow hla hlb ⊢
  by_contra hno
  push Not at hno
  have hdec : ∀ x, a ≤ x → x ≤ b →
      (cellProfile R (x - 1) c = cellProfile R x c ∧
        cellProfile R (x - 1) (c - 1) = cellProfile R x (c - 1)) ∨
      (cellProfile R (x - 1) (c - 1) = cellProfile R (x - 1) c ∧
        cellProfile R x (c - 1) = cellProfile R x c) := fun x h1 h2 => by
    have := hno x h1 h2
    unfold IsTurn at this
    tauto
  have hA := (hdec a le_rfl hab.le).resolve_left fun h => hla h.1
  have hbelow : ∀ n : ℕ, a + n < b → cellProfile R (a + n) (c - 1) = cellProfile R a c := by
    intro n hn
    induction n with
    | zero => simpa using hA.2
    | succ n ih =>
      have ih := ih (by omega)
      push_cast at hn ⊢
      have e : a + (n + 1) - 1 = a + n := by ring
      rcases hdec (a + (n + 1)) (by omega) (by omega) with h | h <;> rw [e] at h
      · exact h.2.symm.trans ih
      · exact h.2.trans (hrow _ (by omega) (by omega))
  refine k.not_below ⟨fun x h1 h2 => ?_, hA.1 ▸ hla, ?_⟩
  all_goals simp only at *
  · have h := hbelow (x - a).toNat (by omega)
    rwa [show a + ((x - a).toNat : ℤ) = x by omega] at h
  · have hB' := (hdec b hab.le le_rfl).resolve_left fun h =>
      hlb (h.1.symm.trans (hrow _ (by omega) (by omega)))
    exact hB'.2 ▸ hlb

/-- The corners of the square and the crossings of the sides of meeting shadows. -/
def turnCandidates (R : List Run) : List (ℤ × ℤ) :=
  [(-(boxRadius R : ℤ), -(boxRadius R : ℤ)), (-(boxRadius R : ℤ), (boxRadius R : ℤ)),
    ((boxRadius R : ℤ), -(boxRadius R : ℤ)), ((boxRadius R : ℤ), (boxRadius R : ℤ))] ++
    (meetingPairs R).flatMap fun q =>
      [(2 * min q.1.1.1 q.1.2.1, 2 * min q.2.1.2.1 q.2.2.2.1),
        (2 * min q.1.1.1 q.1.2.1, 2 * max q.2.1.2.1 q.2.2.2.1 + 1),
        (2 * max q.1.1.1 q.1.2.1 + 1, 2 * min q.2.1.2.1 q.2.2.2.1),
        (2 * max q.1.1.1 q.1.2.1 + 1, 2 * max q.2.1.2.1 q.2.2.2.1 + 1)]

/-- A cell which no run covers in one of the first two coordinates has the empty column. -/
theorem cellInTube_eq_false_of_margin {i j k : ℤ}
    (h : i + 2 ≤ -(boxRadius R : ℤ) + 4 ∨ (boxRadius R : ℤ) - 4 < i ∨
      j + 2 ≤ -(boxRadius R : ℤ) + 4 ∨ (boxRadius R : ℤ) - 4 < j) :
    cellInTube R i j k = false := by
  refine Bool.eq_false_iff.2 fun hc => ?_
  obtain ⟨r, hr, hc⟩ := (cellInTube_iff (c := ![i, j, k])).1 hc
  obtain ⟨h1, h2⟩ := hc 0
  obtain ⟨h3, h4⟩ := hc 1
  have := endCoord_bounds hr 0
  have := endCoord_bounds hr 1
  simp at h1 h2 h3 h4
  omega

/-- Profiles of cells of the square which are in the margin are equal. -/
theorem cellProfile_eq_of_margin {i j i' j' : ℤ} (h : InSquare R i j) (h' : InSquare R i' j')
    (hm : i + 2 ≤ -(boxRadius R : ℤ) + 4 ∨ (boxRadius R : ℤ) - 4 < i ∨
      j + 2 ≤ -(boxRadius R : ℤ) + 4 ∨ (boxRadius R : ℤ) - 4 < j)
    (hm' : i' + 2 ≤ -(boxRadius R : ℤ) + 4 ∨ (boxRadius R : ℤ) - 4 < i' ∨
      j' + 2 ≤ -(boxRadius R : ℤ) + 4 ∨ (boxRadius R : ℤ) - 4 < j') :
    cellProfile R i j = cellProfile R i' j' := by
  unfold cellProfile InSquare at *
  rw [if_pos h, if_pos h']
  simp [cellInTube_eq_false_of_margin hm, cellInTube_eq_false_of_margin hm']

/-- Outside the square profiles are empty. -/
theorem cellProfile_eq_nil {i j : ℤ} (h : ¬InSquare R i j) : cellProfile R i j = [] :=
  not_not.1 fun hne => h (cellProfile_ne_nil_iff.1 hne)

/-- Profiles differing across a line show a run with a side on it. -/
theorem exists_side_of_profile_ne {i j i' j' : ℤ} (h : InSquare R i j) (h' : InSquare R i' j')
    (hne : cellProfile R i j ≠ cellProfile R i' j') :
    ∃ r ∈ R, (coversPlane r.1.1 r.2.1 i ∧ coversPlane r.1.2.1 r.2.2.1 j ∧
        ¬(coversPlane r.1.1 r.2.1 i' ∧ coversPlane r.1.2.1 r.2.2.1 j')) ∨
      (coversPlane r.1.1 r.2.1 i' ∧ coversPlane r.1.2.1 r.2.2.1 j' ∧
        ¬(coversPlane r.1.1 r.2.1 i ∧ coversPlane r.1.2.1 r.2.2.1 j)) := by
  by_contra hno
  push Not at hno
  refine hne ?_
  unfold cellProfile InSquare at *
  rw [if_pos h, if_pos h']
  refine List.map_congr_left fun k _ => Bool.eq_iff_iff.2 ?_
  simp only [cellInTube, List.any_eq_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩ <;> rintro ⟨r, hr, ⟨h1, h2⟩, h3⟩
  · exact ⟨r, hr, (hno r hr).1 h1 h2, h3⟩
  · exact ⟨r, hr, (hno r hr).2 h1 h2, h3⟩

/-- A turn is one of the candidates. -/
theorem mem_turnCandidates_of_isTurn {x y : ℤ} (h : IsTurn R x y) : (x, y) ∈ turnCandidates R := by
  set N := (boxRadius R : ℤ) with hN
  have h4 : 4 ≤ N := by simp [hN, boxRadius]
  have hsq : ∀ i j, InSquare R i j ↔ -N ≤ i ∧ i < N ∧ -N ≤ j ∧ j < N := fun _ _ => Iff.rfl
  by_cases hcor : (x = -N ∨ x = N) ∧ (y = -N ∨ y = N)
  · obtain ⟨rfl | rfl, rfl | rfl⟩ := hcor <;> simp [turnCandidates, ← hN]
  refine List.mem_append.2 (.inr (List.mem_flatMap.2 ?_))
  have hx : -N < x ∧ x < N ∧ -N < y ∧ y < N := by
    refine by_contra fun hout => ?_
    -- near or beyond the sides of the square the profiles are equal along the side
    have key : ∀ i j i' j', (InSquare R i j ↔ InSquare R i' j') →
        (InSquare R i j → (i ≤ -N ∨ N - 1 ≤ i ∨ j ≤ -N ∨ N - 1 ≤ j) ∧
          (i' ≤ -N ∨ N - 1 ≤ i' ∨ j' ≤ -N ∨ N - 1 ≤ j')) →
        cellProfile R i j = cellProfile R i' j' := fun i j i' j' hiff hm => by
      by_cases h1 : InSquare R i j
      · obtain ⟨m, m'⟩ := hm h1
        exact cellProfile_eq_of_margin h1 (hiff.1 h1) (by omega) (by omega)
      · rw [cellProfile_eq_nil h1, cellProfile_eq_nil fun h2 => h1 (hiff.2 h2)]
    by_cases hx' : x ≤ -N ∨ N ≤ x
    · refine h.2 ⟨key _ _ _ _ ?_ ?_, key _ _ _ _ ?_ ?_⟩ <;> simp only [hsq] <;> omega
    · refine h.1 ⟨key _ _ _ _ ?_ ?_, key _ _ _ _ ?_ ?_⟩ <;> simp only [hsq] <;> omega
  have hin : ∀ i j, x - 1 ≤ i → i ≤ x → y - 1 ≤ j → j ≤ y → InSquare R i j :=
    fun i j _ _ _ _ => (hsq i j).2 (by omega)
  obtain ⟨hrow, hcol⟩ := h
  -- a run with an upright side through the point
  have hV : ∃ r ∈ R, (x = 2 * min r.1.1 r.2.1 ∨ x = 2 * max r.1.1 r.2.1 + 1) ∧
      2 * min r.1.2.1 r.2.2.1 ≤ y ∧ y ≤ 2 * max r.1.2.1 r.2.2.1 + 1 := by
    rw [not_and_or] at hrow
    obtain ⟨j, hj, hne⟩ : ∃ j, (j = y ∨ j = y - 1) ∧
        cellProfile R (x - 1) j ≠ cellProfile R x j := by
      rcases hrow with h | h
      exacts [⟨y, .inl rfl, h⟩, ⟨y - 1, .inr rfl, h⟩]
    obtain ⟨r, hr, hr'⟩ := exists_side_of_profile_ne (hin (x - 1) j le_rfl (by omega) (by omega)
      (by omega)) (hin x j (by omega) le_rfl (by omega) (by omega)) hne
    exact ⟨r, hr, by simp only [coversPlane_iff] at hr'; omega⟩
  -- a run with a level side through the point
  have hH : ∃ r ∈ R, (y = 2 * min r.1.2.1 r.2.2.1 ∨ y = 2 * max r.1.2.1 r.2.2.1 + 1) ∧
      2 * min r.1.1 r.2.1 ≤ x ∧ x ≤ 2 * max r.1.1 r.2.1 + 1 := by
    rw [not_and_or] at hcol
    obtain ⟨i, hi, hne⟩ : ∃ i, (i = x ∨ i = x - 1) ∧
        cellProfile R i (y - 1) ≠ cellProfile R i y := by
      rcases hcol with h | h
      exacts [⟨x - 1, .inr rfl, h⟩, ⟨x, .inl rfl, h⟩]
    obtain ⟨r, hr, hr'⟩ := exists_side_of_profile_ne (hin i (y - 1) (by omega) (by omega) le_rfl
      (by omega)) (hin i y (by omega) (by omega) (by omega) le_rfl) hne
    exact ⟨r, hr, by simp only [coversPlane_iff] at hr'; omega⟩
  obtain ⟨r, hr, hrx, hry⟩ := hV
  obtain ⟨s, hs, hsy, hsx⟩ := hH
  refine ⟨(r, s), List.mem_filter.2 ⟨List.mem_product.2 ⟨hr, hs⟩,
    decide_eq_true ?_⟩, ?_⟩
  · unfold ShadowsMeet
    simp only
    omega
  · rcases hrx with e | e <;> rcases hsy with e' | e' <;> simp [e, e']

/-- There are at most a bounded multiple of blocks for each meeting pair. -/
theorem length_blocks_le (R : List Run) :
    (blocks R).length ≤ 8 * ((meetingPairs R).length + 1) := by
  classical
  have ex : ∀ B : Block, ∃ x, B ∈ blocks R → B.1 ≤ x ∧ x ≤ B.2.1 ∧ IsTurn R x B.2.2.1 := fun B => by
    by_cases hB : B ∈ blocks R
    · obtain ⟨x, hx⟩ := exists_turn_of_block hB
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hB⟩
  choose f hf using ex
  have hsub : ∀ B ∈ (blocks R).toFinset,
      ((f B, B.2.2.1), decide (f B = B.2.1)) ∈
        (turnCandidates R).toFinset ×ˢ (Finset.univ : Finset Bool) := fun B hB =>
    Finset.mem_product.2 ⟨List.mem_toFinset.2
      (mem_turnCandidates_of_isTurn (hf B (List.mem_toFinset.1 hB)).2.2), Finset.mem_univ _⟩
  have hinj : Set.InjOn (fun B : Block => ((f B, B.2.2.1), decide (f B = B.2.1)))
      (blocks R).toFinset := fun B hB B' hB' he => by
    have hB := List.mem_toFinset.1 hB
    have hB' := List.mem_toFinset.1 hB'
    obtain ⟨h1, h2, -⟩ := hf B hB
    obtain ⟨h1', h2', -⟩ := hf B' hB'
    have k := mem_blocks.1 hB
    have k' := mem_blocks.1 hB'
    simp only [Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨⟨e, ec⟩, eb⟩ := he
    by_cases hb : f B = B.2.1
    · have hb' := eb.1 hb
      exact block_eq_of_cell hB hB' (x := f B - 1) (y := B.2.2.1)
        (by have := k.lt_x; omega) (by omega) le_rfl k.lt_y
        (by have := k'.lt_x; omega) (by omega) ec.ge (ec ▸ k'.lt_y)
    · have hb' := fun h => hb (eb.2 h)
      exact block_eq_of_cell hB hB' (x := f B) (y := B.2.2.1) h1 (by omega) le_rfl k.lt_y
        (e ▸ h1') (by omega) ec.ge (ec ▸ k'.lt_y)
  have h := Finset.card_le_card_of_injOn _ hsub hinj
  rw [List.toFinset_card_of_nodup (nodup_blocks R), Finset.card_product, Finset.card_univ,
    Fintype.card_bool] at h
  have h4 : (turnCandidates R).length = 4 + 4 * (meetingPairs R).length := by
    simp [turnCandidates, List.length_flatMap, mul_comm]
    ring
  have := List.toFinset_card_le (turnCandidates R)
  omega

end Canon.RunTube
