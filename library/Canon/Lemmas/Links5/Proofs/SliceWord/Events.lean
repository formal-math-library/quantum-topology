import Canon.Lemmas.Links5.Proofs.SliceWord.Position
import Canon.Lemmas.Links5.Proofs.SliceWord.Sides
import Canon.Lemmas.Links5.Proofs.SliceWord.Slab

/-!
# The heights where something happens

A polygonal ribbon graph in general position has finitely many heights with a vertex, a coupon or a
crossing. At such a height there is one piece, and at the others the strands run next to each other.

## Main definitions

* `Links5.SliceWord.IsEvent`: at this height there is a vertex, a coupon or a crossing.
* `Links5.SliceWord.through`: the strands through a place.

## Main statements

* `Links5.SliceWord.finite_isEvent`: there are finitely many such heights.
* `Links5.SliceWord.isSlab_of_isEvent`: a slab with one of them.
-/

noncomputable section

open Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

variable (L) in
/-- At this height there is a vertex, a coupon, or a place where the drawing crosses itself. -/
def IsEvent (e : ℝ) : Prop :=
  (∃ a, L.height a = e) ∨ ∃ k l : L.Crossing e, k ≠ l ∧ (L.levelAt e k).1.1 = (L.levelAt e l).1.1

variable (C) in
/-- The strands through a place at a height. -/
def through (e x : ℝ) : Set (Fin C.size) := {i | e ∈ Icc (C.lo i) (C.hi i) ∧ C.place i e 0 = x}

/-- There are finitely many heights with a vertex, a coupon or a crossing. -/
theorem finite_isEvent (hG : IsGeneral L) : {e | IsEvent L e}.Finite := by
  have key : ∀ p : Fin S.numSegments × Fin S.numSegments, {e | ∃ k l : L.Crossing e, k.1 = p.1 ∧
      l.1 = p.2 ∧ k ≠ l ∧ (L.levelAt e k).1.1 = (L.levelAt e l).1.1}.Subsingleton := by
    rintro ⟨k, l⟩ e ⟨k₁, l₁, rfl, rfl, hne, he⟩ e' ⟨k₂, l₂, hk, hl, -, he'⟩
    have hm := hG.slopes e _ _ hne he
    have h : ∀ k y, L.point k (L.paramAt k y) 0 =
        L.pos (S.node k false) 0 + (y - L.pos (S.node k false) 1) * (L.dir k 0 / L.dir k 1) :=
      fun k y => by simp [Layout.point, Layout.paramAt]; ring
    change L.point k₁.1 _ 0 = L.point l₁.1 _ 0 at he
    change L.point k₂.1 _ 0 = L.point l₂.1 _ 0 at he'
    rw [hk, hl] at he'
    rw [h, h] at he he'
    have : (e - e') * (L.dir k₁.1 0 / L.dir k₁.1 1 - L.dir l₁.1 0 / L.dir l₁.1 1) = 0 := by
      linear_combination he - he'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hm))
  refine ((finite_range L.height).union (finite_iUnion fun p => (key p).finite)).subset
    fun e he => ?_
  rcases he with ⟨a, rfl⟩ | ⟨k, l, h⟩
  exacts [.inl ⟨a, rfl⟩, .inr (mem_iUnion.2 ⟨(k.1, l.1), k, l, rfl, rfl, h⟩)]

/-- Things happen only between the bottom and the top. -/
theorem IsEvent.mem_Ioo {e : ℝ} (he : IsEvent L e) (hL : L.IsAdmissible) (hs : L.HasSlopes) :
    e ∈ Ioo (-1 : ℝ) 1 := by
  rcases he with ⟨a, rfl⟩ | ⟨k, -, -⟩
  · exact hL.height_mem a
  · have h := (L.crossing_iff (hs k.1)).1 k.2
    exact ⟨(hL.pos_mem_Icc _).1.trans_lt h.1, h.2.trans_le (hL.pos_mem_Icc _).2⟩

variable (hL : L.IsAdmissible) (hreg : L.IsRegular) (hG : IsGeneral L)
  (hC : IsStrandChart L C strand)
include hL hreg hG hC

/-- Two strands over one place meet at a vertex or a coupon, or they cross. -/
theorem eq_or_isEvent {i j : Fin C.size} {y : ℝ} (hi : y ∈ Icc (C.lo i) (C.hi i))
    (hj : y ∈ Icc (C.lo j) (C.hi j)) (hx : C.place i y 0 = C.place j y 0) :
    i = j ∨ (∃ k l : L.Crossing y, strand k.1 = i ∧ strand l.1 = j ∧ k ≠ l ∧
        (L.levelAt y k).1.1 = (L.levelAt y l).1.1) ∨
      ∃ a, L.height a = y ∧ C.place i y = L.pos (Shape.eventNode a) ∧
        C.place j y = L.pos (Shape.eventNode a) := by
  refine or_iff_not_imp_left.2 fun hij => ?_
  refine (hC.meet hL hreg hG (hL.hasSlopes hreg) hi hj hij hx).imp_left ?_
  rintro ⟨k, l, rfl, rfl⟩
  refine ⟨k, l, rfl, rfl, fun h => hij (by rw [h]), ?_⟩
  change L.point k.1 _ 0 = L.point l.1 _ 0
  rw [hC.place _ _ (L.reaches_of_crossing k), hC.place _ _ (L.reaches_of_crossing l), hx]

/-- Where nothing happens the strands run next to each other. -/
theorem isApart_of_not_isEvent {y : ℝ} (h : ¬ IsEvent L y) : C.IsApart y := fun i j hi hj hx =>
  (eq_or_isEvent hL hreg hG hC hi hj hx).resolve_right fun h' => h (by
    rcases h' with ⟨k, l, -, -, h'⟩ | ⟨a, h', -⟩
    exacts [.inr ⟨k, l, h'⟩, .inl ⟨a, h'⟩])

omit hL hreg hG in
/-- A strand ends inside the box at a vertex or a coupon. -/
theorem exists_height_eq (hs : L.HasSlopes) {i : Fin C.size} {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 1)
    (h : C.lo i = e ∨ C.hi i = e) :
    ∃ a, L.height a = e ∧ C.place i e = L.pos (Shape.eventNode a) := by
  obtain ⟨a, ha, hp⟩ := hC.toIsRead.exists_node_at_end hs (hC.lo_lt_hi i) (h.imp Eq.symm Eq.symm) he
  exact ⟨a, ha, hp.symm⟩

omit hG in
/-- Above the bottom a strand begins only where something happens. -/
theorem isEvent_lo {i : Fin C.size} (h : -1 < C.lo i) : IsEvent L (C.lo i) := by
  have hs := hL.hasSlopes hreg
  obtain ⟨-, n, hn, -⟩ := hC.exists_nodes hs i
  obtain ⟨a, ha, -⟩ := exists_height_eq hC hs
    ⟨h, (hC.lo_lt_hi i).trans_le (hn.symm.trans_le (hL.pos_mem_Icc n).2)⟩ (.inl rfl)
  exact .inl ⟨a, ha⟩

omit hG in
/-- Below the top a strand ends only where something happens. -/
theorem isEvent_hi {i : Fin C.size} (h : C.hi i < 1) : IsEvent L (C.hi i) := by
  have hs := hL.hasSlopes hreg
  obtain ⟨⟨n, hn, -⟩, -⟩ := hC.exists_nodes hs i
  obtain ⟨a, ha, -⟩ := exists_height_eq hC hs
    ⟨((hL.pos_mem_Icc n).1.trans_eq hn).trans_lt (hC.lo_lt_hi i), h⟩ (.inr rfl)
  exact .inl ⟨a, ha⟩

/-- Between two levels in the box the strands end and meet only where something happens. -/
theorem isSlab_of_isEvent {s e t : ℝ} (hse : s < e) (het : e < t) (hs : -1 ≤ s) (ht : t ≤ 1)
    (h : ∀ y ∈ Icc s t, IsEvent L y → y = e) : IsSlab C s e t where
  lt := hse
  gt := het
  lo _ hi := h _ (Ioc_subset_Icc_self hi) (isEvent_lo hL hreg hC (hs.trans_lt hi.1))
  hi _ hi := h _ (Ico_subset_Icc_self hi) (isEvent_hi hL hreg hC (hi.2.trans_le ht))
  apart y hy hye := isApart_of_not_isEvent hL hreg hG hC fun h' => hye (h y hy h')

/-- At the height of a vertex or a coupon this is the only piece. -/
theorem isPiece_height (a : S.EventNode) : IsPiece C (L.height a) (L.pos (Shape.eventNode a) 0)
    (through C (L.height a) (L.pos (Shape.eventNode a) 0)) where
  mem_iff _ := Iff.rfl
  of_end i hi := by
    obtain ⟨b, hb, hp⟩ := exists_height_eq hC (hL.hasSlopes hreg) (hL.height_mem a) hi
    refine ⟨?_, by rw [hp, hreg hb]⟩
    rcases hi with hi | hi <;> rw [← hi]
    exacts [left_mem_Icc.2 (hC.lo_lt_hi i).le, right_mem_Icc.2 (hC.lo_lt_hi i).le]
  apart i j hi hi' hj hij := by
    rcases eq_or_isEvent hL hreg hG hC hi' hj hij with h | ⟨k, l, -, -, hne, h⟩ | ⟨b, hb, h, -⟩
    · exact h
    · exact absurd ((hG.event a).1 h) hne
    · exact absurd ⟨hi', by rw [h, hreg hb]⟩ hi

/-- Where two segments cross this is the only piece. -/
theorem isPiece_crossing {e : ℝ} {k l : L.Crossing e} (hkl : k ≠ l)
    (hx : (L.levelAt e k).1.1 = (L.levelAt e l).1.1) :
    IsPiece C e (C.place (strand k.1) e 0) (through C e (C.place (strand k.1) e 0)) where
  mem_iff _ := Iff.rfl
  of_end i hi := by
    have hs := hL.hasSlopes hreg
    have h := (L.crossing_iff (hs k.1)).1 k.2
    obtain ⟨a, rfl, -⟩ := exists_height_eq hC hs
      ⟨(hL.pos_mem_Icc _).1.trans_lt h.1, h.2.trans_le (hL.pos_mem_Icc _).2⟩ hi
    exact absurd ((hG.event a).1 hx) hkl
  apart i j hi hi' hj hij := by
    rcases eq_or_isEvent hL hreg hG hC hi' hj hij with h | ⟨k', l', rfl, rfl, hne, h⟩ | ⟨b, rfl, -⟩
    · exact h
    · refine absurd ⟨hi', ?_⟩ hi
      rcases hG.pair e k l k' l' hkl hx hne h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · change L.point k.1 _ 0 = L.point k'.1 _ 0 at hx
        rw [hC.place _ _ (L.reaches_of_crossing k), hC.place _ _ (L.reaches_of_crossing k')] at hx
        exact hx.symm
    · exact absurd ((hG.event b).1 hx) hkl

end Links5.SliceWord
